import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup39

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20035 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 2 ∨ ¬ v 43 ∨ ¬ v 87 ∨ v 16 ∨ v 12 ∨ v 71 ∨ v 190 ∨ v 226 ∨ ¬ v 5 ∨ v 193 ∨ v 229 ∨ v 4 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  exact u4x4 (d7864 v h) b71 b2 b15 b11

theorem d20036 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 32 ∨ v 21 ∨ v 80 ∨ v 6 ∨ ¬ v 76 ∨ v 77 ∨ v 107 ∨ ¬ v 26 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u7x1 (d19910 v h) (neg2 b76) (neg2 b26) b4 b154 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u14x0 (d20032 v h) (neg2 b87) (neg2 b158) (neg2 b32) b80 b6 (neg2 b22) b77 (neg2 b5) (neg2 b73) (neg2 b26) (neg2 b72) b74 b18
  have b2 : ¬ v 2 := u18x0 (d20033 v h) (neg2 b43) (neg2 b156) b266 b282 b366 (neg2 b32) b21 (neg2 b22) (neg2 b76) b107 b193 b229 b121 (neg2 b26) b348 b74 b18
  have b42 : v 42 := u14x0 (d20035 v h) b2 (neg2 b43) (neg2 b87) b16 b12 b71 b190 b226 (neg2 b5) b193 b229 b4 (neg2 b70)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b148 : v 148 := u11x2 (d19711 v h) (neg2 b32) b261 (neg2 b73) (neg2 b87) (neg2 b42) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b147 : ¬ v 147 := u3x0 h.g25.c3421 (neg2 b87) b48
  exact u5x5 (d17154 v h) b24 (neg2 b73) (neg2 b148) b147 b146

theorem d20037 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u7x1 (d19910 v h) (neg2 b76) (neg2 b26) b4 b154 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b80 : ¬ v 80 := u8x5 (d16085 v h) b75 (neg2 b72) b74 b27 (neg2 b3) (neg2 b25) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b69 : ¬ v 69 := u5x1 h.g11.c1148 b6 (neg2 b70) b75 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b158 : ¬ v 158 := u12x0 (d20036 v h) (neg2 b32) b21 b80 b6 (neg2 b76) b77 b107 (neg2 b26) b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b116 : v 116 := u12x1 (d18468 v h) (neg2 b72) (neg2 b163) (neg2 b122) b41 (neg2 b5) b85 b4 (neg2 b2) b6 b101 b118
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b79 : ¬ v 79 := u3x1 h.g26.c3511 (neg2 b161) b27
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19142 v h) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b189 : v 189 := u15x10 (d19722 v h) (neg2 b73) (neg2 b116) b158 (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) b33 b34 (neg2 b26) b4 b41 b74 b18
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  exact u4x4 (d17083 v h) b256 (neg2 b84) b374 b373

theorem d20038 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 44 ∨ v 78 ∨ ¬ v 156 ∨ ¬ v 76 ∨ ¬ v 73 ∨ v 121 ∨ v 4 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  exact u12x12 (d19075 v h) b4 b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18

theorem d20039 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 156 ∨ ¬ v 158 ∨ ¬ v 6 ∨ v 139 ∨ v 30 ∨ ¬ v 76 ∨ v 75 ∨ v 121 ∨ ¬ v 26 ∨ v 27 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b139 : ¬ v 139 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b34 : v 34 := u14x0 (d19855 v h) b197 b233 b125 b235 b43 (neg2 b6) (neg2 b158) b75 b27 (neg2 b76) (neg2 b26) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b78 : ¬ v 78 := u12x0 (d19768 v h) b235 b126 b198 b19 b43 b27 (neg2 b73) (neg2 b87) (neg2 b158) b81 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b42 : v 42 := u10x0 (d20038 v h) (neg2 b44) b78 (neg2 b156) (neg2 b76) (neg2 b73) b121 b4 b74 b18
  have b2 : ¬ v 2 := u7x3 (d19800 v h) (neg2 b42) b75 b30 (neg2 b34) (neg2 b26) b74
  have b194 : v 194 := u13x1 (d19773 v h) b43 b19 b261 b75 (neg2 b87) (neg2 b76) (neg2 b42) (neg2 b158) (neg2 b34) (neg2 b26) b74 b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u3x3 h.g48.c6823 (neg2 b308) (neg2 b244) b10

theorem d20040 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 156 ∨ ¬ v 76 ∨ v 107 ∨ v 121 ∨ ¬ v 26 ∨ v 348 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b23 : ¬ v 23 := u11x5 (d19065 v h) b4 b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b78 : v 78 := u11x0 (d19767 v h) b228 b192 b122 (neg2 b2) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b252 : ¬ v 252 := u10x3 (d19850 v h) (neg2 b2) b122 (neg2 b43) (neg2 b156) (neg2 b76) (neg2 b26) b4 b74 b18
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b349 : v 349 := u4x3 (d17041 v h) b252 (neg2 b87) b348
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b214 : v 214 := u5x3 (d17261 v h) b23 (neg2 b73) (neg2 b216) b215
  have b14 : v 14 := u3x2 h.g30.c3849 (neg2 b214) (neg2 b70)
  have b31 : v 31 := u3x2 h.g30.c3851 (neg2 b214) (neg2 b78)
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d20041 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 42 ∨ v 2 ∨ ¬ v 87 ∨ ¬ v 26 ∨ ¬ v 72 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b134 : ¬ v 134 := u3x0 h.g24.c3338 (neg2 b87) b45
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  exact u6x6 (d13766 v h) b10 b206 b242 b136 (neg2 b72) b2

theorem d20042 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 2 ∨ ¬ v 87 ∨ v 261 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 72 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b29 : ¬ v 29 := u9x0 (d20041 v h) (neg2 b42) b2 (neg2 b87) (neg2 b26) (neg2 b72) (neg2 b3) (neg2 b25) (neg2 b70)
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b148 : v 148 := u11x2 (d19711 v h) (neg2 b32) b261 (neg2 b73) (neg2 b87) (neg2 b42) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b147 : ¬ v 147 := u3x0 h.g25.c3421 (neg2 b87) b48
  exact u5x5 (d17154 v h) b24 (neg2 b73) (neg2 b148) b147 b146

theorem d20043 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u8x0 (d20037 v h) (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u7x1 (d19910 v h) (neg2 b76) (neg2 b26) b4 b154 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b139 : ¬ v 139 := u3x0 h.g24.c3368 (neg2 b72) b12
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : v 43 := u13x0 (d20039 v h) (neg2 b156) (neg2 b158) (neg2 b6) b139 b30 (neg2 b76) b75 b121 (neg2 b26) b27 b74 b18
  have b2 : ¬ v 2 := u10x0 (d20040 v h) (neg2 b43) (neg2 b156) (neg2 b76) b107 b121 (neg2 b26) b348 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b42 : ¬ v 42 := u13x0 (d20042 v h) b2 (neg2 b87) b261 b75 (neg2 b26) b27 (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b16 : v 16 := u14x4 (d20035 v h) b42 b2 (neg2 b43) (neg2 b87) b12 b71 b190 b226 (neg2 b5) b193 b229 b4 (neg2 b70)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d20044 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 83 ∨ ¬ v 163 ∨ ¬ v 2 ∨ v 162 ∨ ¬ v 6 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ ¬ v 72 ∨ v 85 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b80 : v 80 := u7x1 (d18720 v h) b79 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b11 : v 11 := u4x3 (d7918 v h) b79 b7 b15
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b35 : ¬ v 35 := u4x2 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b38)
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d20045 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u8x0 (d20043 v h) (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u8x0 (d20037 v h) (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : ¬ v 71 := u7x1 (d19910 v h) (neg2 b76) (neg2 b26) b4 b154 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b34 : ¬ v 34 := u7x4 (d19800 v h) (neg2 b42) b75 b30 (neg2 b2) (neg2 b26) b74
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b79 : v 79 := u15x0 (d20044 v h) (neg2 b38) (neg2 b42) (neg2 b83) (neg2 b163) (neg2 b2) b162 (neg2 b6) b75 (neg2 b26) b27 (neg2 b72) b85 (neg2 b70) b74
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b86 : v 86 := u7x3 (d20000 v h) (neg2 b76) b161 b156 b19 b85 b18
  have b29 : v 29 := u16x1 (d19725 v h) b75 b161 b228 b192 (neg2 b73) (neg2 b163) (neg2 b2) (neg2 b42) (neg2 b38) (neg2 b22) (neg2 b26) b4 b85 b74 b18
  have b199 : v 199 := u8x2 (d18635 v h) (neg2 b29) b235 (neg2 b42) b127 (neg2 b26) (neg2 b25) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  exact u6x6 (d17229 v h) b19 (neg2 b73) b196 (neg2 b199) b198 b197

theorem d20046 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 163 ∨ ¬ v 120 ∨ v 162 ∨ v 85 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20047 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u8x0 (d20037 v h) (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b158 : ¬ v 158 := u8x0 (d20043 v h) (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u6x0 (d20046 v h) (neg2 b163) (neg2 b120) b162 b85 b101
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  exact u9x9 (d20045 v h) (neg2 b42) b43 (neg2 b76) b75 (neg2 b26) b27 b41 b74 b18

theorem d20049 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 11 ∨ v 43 ∨ v 230 ∨ ¬ v 6 ∨ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u11x11 (d19894 v h) b43 (neg2 b244) b230 (neg2 b11) b75 (neg2 b6) b76 (neg2 b26) b331 b74 b18

theorem d20050 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 43 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : v 33 := u7x2 (d18662 v h) b43 (neg2 b25) b76 b189 (neg2 b3) b18
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d20051 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 194 ∨ v 230 ∨ ¬ v 6 ∨ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b189 : v 189 := u7x0 (d20050 v h) b43 b2 b76 (neg2 b26) b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b11 : ¬ v 11 := u10x1 (d20049 v h) (neg2 b189) b43 b230 (neg2 b6) b76 b75 (neg2 b26) b74 b18
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u7x7 (d13516 v h) b194 b230 b14 b16 (neg2 b13) (neg2 b15) b122

theorem d20052 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 87 ∨ v 71 ∨ ¬ v 6 ∨ v 2 ∨ v 190 ∨ v 226 ∨ ¬ v 5 ∨ v 193 ∨ v 229 ∨ v 4 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b43) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b16 : v 16 := u14x4 (d20035 v h) b42 b2 (neg2 b43) (neg2 b87) b12 b71 b190 b226 (neg2 b5) b193 b229 b4 (neg2 b70)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d20053 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b76 : ¬ v 76 := u7x0 (d20047 v h) b75 (neg2 b26) b27 b41 b74 b18
  have b2 : ¬ v 2 := u6x1 (d19137 v h) b75 b76 (neg2 b26) b74 b18
  have b6 : v 6 := u7x1 (d18643 v h) b75 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b42 : ¬ v 42 := u13x0 (d20042 v h) b2 (neg2 b87) b261 b75 (neg2 b26) b27 (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : v 43 := u10x0 (d20051 v h) b194 b230 (neg2 b6) b76 b75 (neg2 b26) b41 b74 b18
  have b46 : ¬ v 46 := u14x0 (d20052 v h) (neg2 b43) b42 (neg2 b87) b71 (neg2 b6) b2 b190 b226 (neg2 b5) b193 b229 b4 (neg2 b70)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b24 : v 24 := u5x4 h.g12.c1402 b18 (neg2 b73) b22 b71
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d20054 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b75 : v 75 := u6x0 (d20053 v h) (neg2 b26) b27 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b76 : v 76 := u4x1 (d19831 v h) (neg2 b118) (neg2 b25) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  exact u10x10 (d19755 v h) (neg2 b76) (neg2 b33) b158 b228 b192 b120 b34 b4 b74 b18

theorem d20055 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 76 ∨ v 75 ∨ v 78 ∨ v 27 ∨ ¬ v 72 ∨ v 85 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b80 : ¬ v 80 := u8x5 (d16085 v h) b75 (neg2 b72) b74 b27 (neg2 b3) (neg2 b25) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b19 : v 19 := u10x8 (d20006 v h) (neg2 b76) b125 b161 b197 (neg2 b73) b160 b124 b196 b85
  have b49 : ¬ v 49 := u7x0 (d19306 v h) b80 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b81 : v 81 := u5x0 (d17113 v h) (neg2 b127) b124 b125 b126
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b35 : v 35 := u4x3 (d17359 v h) b106 b107 (neg2 b81)
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d20056 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u8x4 (d19805 v h) (neg2 b76) b120 b156 b118 b154 (neg2 b70) b18
  have b6 : v 6 := u12x0 (d20055 v h) (neg2 b76) b75 b78 b27 (neg2 b72) b85 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b43 : v 43 := u8x2 (d19977 v h) (neg2 b76) (neg2 b6) b27 (neg2 b4) b41 b74 b18
  have b86 : v 86 := u7x3 (d20000 v h) (neg2 b76) b161 b156 b19 b85 b18
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d20057 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 120 ∨ v 156 ∨ v 118 ∨ ¬ v 72 ∨ v 154 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d20058 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b76 : ¬ v 76 := u6x0 (d20056 v h) b75 b27 b41 b74 b18
  have b6 : v 6 := u7x1 (d18643 v h) b75 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b2 : ¬ v 2 := u4x0 h.g0.c8 (neg2 b5) (neg2 b4) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b43 : v 43 := u9x3 (d19980 v h) b75 (neg2 b158) (neg2 b6) b27 (neg2 b4) b41 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  exact u11x11 (d16867 v h) (neg2 b72) (neg2 b70) (neg2 b6) b59 b27 b80 b77 b8 b261 (neg2 b5) b78

theorem d20059 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 75 ∨ v 26 ∨ v 27 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b79 : v 79 := u8x1 (d19958 v h) (neg2 b118) (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d20060 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 211 ∨ v 247 ∨ v 175 ∨ v 8 ∨ v 30 ∨ ¬ v 19 ∨ ¬ v 22 ∨ v 27 ∨ ¬ v 72 ∨ ¬ v 70 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b79 : v 79 := u5x3 h.g11.c1202 b8 b77 (neg2 b70) (neg2 b72)
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d20061 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 10 ∨ v 79 ∨ v 112 ∨ ¬ v 4 ∨ v 78 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  exact u7x7 (d19381 v h) (neg2 b44) (neg2 b2) (neg2 b42) (neg2 b4) b112 b111 (neg2 b70)

theorem d20062 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 43 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 75 ∨ v 26 ∨ v 27 ∨ ¬ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b22 : v 22 := u5x2 h.g12.c1404 b18 (neg2 b73) (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1467 (neg2 b73) b78 (neg2 b75) (neg2 b76)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b107 : v 107 := u12x0 (d20060 v h) b211 b247 b175 b8 b30 (neg2 b19) (neg2 b22) b27 (neg2 b72) (neg2 b70) b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b77 : v 77 := u5x1 h.g11.c1202 b8 (neg2 b70) b79 (neg2 b72)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b80 : ¬ v 80 := u5x4 h.g14.c1645 b26 (neg2 b77) b30 b71
  have b32 : v 32 := u5x4 h.g14.c1646 b26 (neg2 b77) b30 b71
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b184 : ¬ v 184 := u5x2 (d17211 v h) b24 (neg2 b73) b182 b183
  have b220 : ¬ v 220 := u5x2 (d17267 v h) b24 (neg2 b73) b218 b219
  have b256 : ¬ v 256 := u5x2 (d17315 v h) b24 (neg2 b73) b254 b255
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d20063 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ ¬ v 76 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : ¬ v 73 := u10x0 (d20062 v h) b43 b6 (neg2 b76) (neg2 b75) b26 b27 (neg2 b72) b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b34 : ¬ v 34 := u9x2 (d19372 v h) b157 b156 b78 b80 b79 b154 (neg2 b158) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b2 : ¬ v 2 := u7x1 (d19382 v h) (neg2 b86) (neg2 b42) (neg2 b4) b80 b79 (neg2 b70)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d20064 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 43 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 75 ∨ v 26 ∨ v 27 ∨ ¬ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b22 : v 22 := u5x2 h.g12.c1404 b18 (neg2 b73) (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1467 (neg2 b73) b78 (neg2 b75) (neg2 b76)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  have b175 : ¬ v 175 := u3x0 h.g27.c3600 (neg2 b72) b12
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b211 : ¬ v 211 := u3x0 h.g30.c3832 (neg2 b72) b12
  have b112 : ¬ v 112 := u3x0 h.g22.c3186 (neg2 b72) b8
  have b107 : v 107 := u12x0 (d20060 v h) b211 b247 b175 b8 b30 (neg2 b19) (neg2 b22) b27 (neg2 b72) (neg2 b70) b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u5x1 h.g11.c1202 b8 (neg2 b70) b79 (neg2 b72)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b80 : ¬ v 80 := u5x4 h.g14.c1645 b26 (neg2 b77) b30 b71
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  exact u7x7 (d18134 v h) b80 b44 (neg2 b43) b36 b79 b78 (neg2 b35)

theorem d20065 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 42 ∨ v 80 ∨ v 79 ∨ ¬ v 4 ∨ v 78 ∨ ¬ v 72 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b10 : ¬ v 10 := u9x3 (d20061 v h) (neg2 b42) (neg2 b2) b80 b79 b112 (neg2 b4) b78 (neg2 b70)
  exact u5x5 h.g12.c1256 b8 b10 (neg2 b70) b79 (neg2 b72)

theorem d20066 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 6 ∨ ¬ v 76 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b43 : v 43 := u7x0 (d20063 v h) b6 (neg2 b76) b27 b41 b74 b18
  have b73 : ¬ v 73 := u10x0 (d20064 v h) (neg2 b43) b6 (neg2 b76) (neg2 b75) b26 b27 (neg2 b72) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b2 : ¬ v 2 := u8x0 (d20065 v h) (neg2 b42) b80 b79 (neg2 b4) b78 (neg2 b72) (neg2 b70)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : ¬ v 10 := u4x1 h.g3.c290 (neg2 b4) (neg2 b42) (neg2 b45)
  have b19 : v 19 := u13x7 (d19971 v h) b80 b79 (neg2 b75) b196 (neg2 b158) b156 (neg2 b76) b27 b78 b154 b101 b18
  have b8 : v 8 := u5x0 h.g12.c1256 b10 (neg2 b70) b79 (neg2 b72)
  have b21 : ¬ v 21 := u4x1 h.g5.c435 (neg2 b19) (neg2 b43) (neg2 b45)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u5x5 h.g13.c1494 b20 b21 b78 (neg2 b75) (neg2 b76)

theorem d20067 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 76 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b43 : v 43 := u7x0 (d20063 v h) b6 (neg2 b76) b27 b41 b74 b18
  have b73 : ¬ v 73 := u10x0 (d20064 v h) (neg2 b43) b6 (neg2 b76) (neg2 b75) b26 b27 (neg2 b72) b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b42 : ¬ v 42 := u7x0 (d20066 v h) b6 (neg2 b76) b27 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b10 : v 10 := u5x1 h.g12.c1256 b8 (neg2 b70) b79 (neg2 b72)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d20068 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u6x0 (d20067 v h) (neg2 b76) b27 b41 b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b43 : v 43 := u8x2 (d19977 v h) (neg2 b76) (neg2 b6) b27 (neg2 b4) b41 b74 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b86 : v 86 := u7x3 (d20000 v h) (neg2 b76) b161 b156 b19 b85 b18
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d20069 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 43 ∨ v 134 ∨ v 242 ∨ v 206 ∨ v 162 ∨ v 160 ∨ v 76 ∨ v 27 ∨ ¬ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b163 : ¬ v 163 := u7x2 (d18632 v h) (neg2 b79) b162 b160 b43 b27 b106
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d20070 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 42 ∨ v 43 ∨ v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b79 : ¬ v 79 := u12x0 (d20069 v h) b43 b134 b242 b206 b162 b160 b76 b27 (neg2 b72) b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b80 : v 80 := u8x2 (d20065 v h) (neg2 b2) (neg2 b42) b79 (neg2 b4) b78 (neg2 b72) (neg2 b70)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b34 : v 34 := u14x0 (d19959 v h) b198 (neg2 b158) (neg2 b2) b118 (neg2 b19) b120 b121 b6 b43 b27 b26 b74 b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : v 189 := u7x4 (d18662 v h) b43 (neg2 b25) b33 b76 (neg2 b3) b18
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b122 : v 122 := u15x0 (d18656 v h) (neg2 b4) (neg2 b158) b26 (neg2 b2) (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 b27 (neg2 b25) b101 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b235 : ¬ v 235 := u5x1 (d16996 v h) b43 (neg2 b86) b320 b321
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b199 : v 199 := u5x3 h.g35.c4483 b18 (neg2 b122) (neg2 b158) b235
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b230 : v 230 := u5x4 h.g37.c4766 b6 b35 b43 (neg2 b199)
  exact u6x6 (d17082 v h) b26 (neg2 b230) b371 b369 (neg2 b80) b370

theorem d20071 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 270 ∨ v 266 ∨ v 43 ∨ v 134 ∨ v 242 ∨ v 206 ∨ v 21 ∨ v 6 ∨ v 26 ∨ v 27 ∨ ¬ v 72 ∨ ¬ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : v 10 := u6x0 (d14397 v h) (neg2 b72) b134 b206 b242 b2
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u5x5 (d17379 v h) (neg2 b127) b27 b271 b272 b270

theorem d20072 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u12x0 (d20069 v h) b43 b134 b242 b206 b162 b160 b76 b27 (neg2 b72) b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b2 : v 2 := u14x0 (d20071 v h) b270 b266 b43 b134 b242 b206 b21 b6 b26 b27 (neg2 b72) (neg2 b3) (neg2 b25)
  have b42 : ¬ v 42 := u8x1 (d20070 v h) (neg2 b2) b43 b6 b27 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : ¬ v 5 := u4x0 h.g0.c42 (neg2 b7) (neg2 b19) (neg2 b20)
  exact u10x10 (d18629 v h) b5 b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)

theorem d20073 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 6 ∨ v 76 ∨ ¬ v 4 ∨ ¬ v 75 ∨ v 26 ∨ v 27 ∨ ¬ v 72 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b80 : v 80 := u8x2 (d20065 v h) (neg2 b2) (neg2 b42) b79 (neg2 b4) b78 (neg2 b72) (neg2 b70)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b69 : ¬ v 69 := u5x1 h.g11.c1145 b6 b74 b14 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b11 : v 11 := u6x2 (d16827 v h) b22 b18 (neg2 b75) b12 b69
  exact u4x4 h.g1.c82 (neg2 b11) (neg2 b13) (neg2 b30) (neg2 b31)

theorem d20074 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 42 ∨ v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u6x0 (d20072 v h) b6 b27 b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b2 : ¬ v 2 := u13x0 (d20073 v h) b79 (neg2 b42) (neg2 b43) b6 b76 (neg2 b4) (neg2 b75) b26 b27 (neg2 b72) b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u4x0 (d19693 v h) b71 (neg2 b4) b2
  have b10 : v 10 := u6x0 (d14397 v h) (neg2 b72) b134 b206 b242 b2
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b67 : v 67 := u5x3 h.g17.c2141 b41 b45 b66 b68
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u4x4 (d13824 v h) b14 b13 (neg2 b72) (neg2 b70)

theorem d20075 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u6x0 (d20072 v h) b6 b27 b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u7x0 (d20074 v h) (neg2 b42) b6 b27 b41 b74 b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b2 : ¬ v 2 := u4x0 h.g1.c120 (neg2 b5) (neg2 b42) (neg2 b43)
  exact u6x6 (d14397 v h) b10 (neg2 b72) b134 b206 b242 b2

theorem d20076 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 111 ∨ ¬ v 19 ∨ ¬ v 73 ∨ ¬ v 75 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  exact u4x4 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b19) (neg2 b20)

theorem d20077 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 111 ∨ v 42 ∨ ¬ v 19 ∨ ¬ v 73 ∨ v 6 ∨ v 118 ∨ ¬ v 75 ∨ v 26 ∨ v 27 ∨ v 154 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u7x0 (d20076 v h) (neg2 b5) b111 (neg2 b19) (neg2 b73) (neg2 b75) b78
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b230 : v 230 := u5x4 h.g37.c4745 b6 b35 b158 b194
  exact u5x5 h.g35.c4493 b18 (neg2 b122) b42 b199 (neg2 b230)

theorem d20078 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 111 ∨ v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u6x0 (d20075 v h) b6 b27 b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b26 : ¬ v 26 := u5x0 (d20054 v h) b27 b41 b74 b18
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b5 : ¬ v 5 := u14x0 (d20077 v h) (neg2 b2) b111 b42 (neg2 b19) (neg2 b73) b6 b118 (neg2 b75) b26 b27 b154 b101 b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20079 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 134 ∨ v 242 ∨ v 206 ∨ ¬ v 73 ∨ v 76 ∨ v 27 ∨ ¬ v 72 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : v 10 := u6x0 (d14397 v h) (neg2 b72) b134 b206 b242 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20080 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b2 : v 2 := u13x0 (d20079 v h) b134 b242 b206 (neg2 b73) b76 b27 (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b111 : v 111 := u7x1 (d20078 v h) (neg2 b2) b6 b27 b41 b74 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d20082 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ ¬ v 73 ∨ v 180 ∨ v 143 ∨ v 215 ∨ v 251 ∨ v 250 ∨ v 214 ∨ v 142 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20083 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 72 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d20084 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u5x0 (d20058 v h) b27 b41 b74 b18
  have b76 : ¬ v 76 := u5x0 (d20068 v h) b27 b41 b74 b18
  have b6 : v 6 := u5x0 (d20080 v h) b27 b41 b74 b18
  have b29 : ¬ v 29 := u7x0 (d20083 v h) (neg2 b75) (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b73 : ¬ v 73 := u9x1 (d20082 v h) b23 b180 b143 b215 b251 b250 b214 b142
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20085 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 158 ∨ ¬ v 87 ∨ ¬ v 73 ∨ v 19 ∨ v 6 ∨ ¬ v 72 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  exact u10x10 (d19681 v h) b6 b197 b233 b125 b19 (neg2 b73) (neg2 b72) (neg2 b158) (neg2 b70) b18

theorem d20086 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b71 : ¬ v 71 := u7x1 (d19910 v h) (neg2 b76) (neg2 b26) b4 b154 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b43 : v 43 := u9x0 (d20085 v h) (neg2 b158) (neg2 b87) (neg2 b73) b19 b6 (neg2 b72) (neg2 b70) b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b16 : v 16 := u14x4 (d20035 v h) b42 b2 (neg2 b43) (neg2 b87) b12 b71 b190 b226 (neg2 b5) b193 b229 b4 (neg2 b70)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b267 : ¬ v 267 := u7x0 (d18429 v h) b11 b176 b274 b21 b6 (neg2 b70)
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b125 : v 125 := u6x4 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b126
  have b83 : v 83 := u2x1 h.g23.c3275 (neg2 b125)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b40 : ¬ v 40 := u4x3 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b37)
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g44.c6307 b24 b40 b48 b199 b235

theorem d20087 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 43 ∨ ¬ v 2 ∨ v 26 ∨ v 112 ∨ ¬ v 10 ∨ ¬ v 73 ∨ v 157 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b69 : ¬ v 69 := u5x2 (d15697 v h) (neg2 b70) (neg2 b72) b19 b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : v 158 := u18x0 (d18470 v h) b41 (neg2 b5) b112 b85 (neg2 b10) b69 b4 b43 (neg2 b2) (neg2 b73) b26 (neg2 b27) (neg2 b25) b101 b118 (neg2 b3) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : ¬ v 87 := u9x2 (d20085 v h) b43 (neg2 b158) (neg2 b73) b19 b6 (neg2 b72) (neg2 b70) b18
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20088 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 45 ∨ v 43 ∨ v 21 ∨ ¬ v 73 ∨ v 126 ∨ v 234 ∨ v 198 ∨ v 124 ∨ v 196 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d20089 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 80 ∨ v 26 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 69 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b22 : v 22 := u5x2 h.g12.c1407 b18 (neg2 b73) b23 (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1624 b26 b69 b31 (neg2 b80)
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d20090 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 2 ∨ v 79 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b4 : v 4 := u11x0 (d20087 v h) b43 (neg2 b2) b26 b112 (neg2 b10) (neg2 b73) b157 b41 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u5x0 h.g13.c1464 (neg2 b73) b78 b79 (neg2 b76)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u5x2 (d15697 v h) (neg2 b70) (neg2 b72) b19 b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b80 : v 80 := u8x2 (d20065 v h) (neg2 b2) (neg2 b42) b79 (neg2 b4) b78 (neg2 b72) (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b87 : ¬ v 87 := u11x0 (d20088 v h) b45 b43 b21 (neg2 b73) b126 b234 b198 b124 b196 b19
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b14 : ¬ v 14 := u8x0 (d20089 v h) (neg2 b80) b26 (neg2 b73) (neg2 b76) b69 b74 b18
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b13 : v 13 := u4x1 (d13824 v h) b14 (neg2 b72) (neg2 b70)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  exact u4x4 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20) (neg2 b23)

theorem d20091 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 42 ∨ v 43 ∨ ¬ v 73 ∨ v 126 ∨ v 234 ∨ v 198 ∨ v 124 ∨ v 196 ∨ v 19 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g35.c4465 b18 b127 b42 b199 b235

theorem d20092 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 2 ∨ v 79 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b42 : ¬ v 42 := u9x0 (d20090 v h) b43 (neg2 b2) b79 b75 (neg2 b76) b41 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u11x0 (d20091 v h) b42 b43 (neg2 b73) b126 b234 b198 b124 b196 b19 b18
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u7x7 (d20000 v h) (neg2 b76) b161 b156 b86 b19 b85 b18

theorem d20094 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 42 ∨ v 44 ∨ v 203 ∨ v 239 ∨ v 131 ∨ v 237 ∨ v 129 ∨ v 201 ∨ v 28 ∨ ¬ v 77 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20095 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b20 : v 20 := u5x0 h.g13.c1464 (neg2 b73) b78 b79 (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b43 : v 43 := u8x0 (d20092 v h) (neg2 b2) b79 b75 (neg2 b76) b41 b74 b18
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b87 : ¬ v 87 := u12x0 (d20094 v h) b42 b44 b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u7x7 (d20000 v h) (neg2 b76) b161 b156 b86 b19 b85 b18

theorem d20097 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 79 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u7x0 (d20095 v h) b79 b75 (neg2 b76) b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b69 : ¬ v 69 := u5x2 (d15697 v h) (neg2 b70) (neg2 b72) b19 b6
  have b14 : ¬ v 14 := u8x0 (d20089 v h) (neg2 b80) b26 (neg2 b73) (neg2 b76) b69 b74 b18
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b13 : v 13 := u4x1 (d13824 v h) b14 (neg2 b72) (neg2 b70)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b31 : v 31 := u7x0 (d15026 v h) b214 b250 b142 b180 (neg2 b77) (neg2 b80)
  exact u4x4 h.g0.c73 (neg2 b5) (neg2 b13) (neg2 b27) (neg2 b31)

theorem d20098 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 33 ∨ v 80 ∨ v 2 ∨ v 79 ∨ v 78 ∨ ¬ v 73 ∨ v 157 ∨ v 19 ∨ v 6 ∨ ¬ v 72 ∨ v 154 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : ¬ v 87 := u9x2 (d20085 v h) b43 (neg2 b158) (neg2 b73) b19 b6 (neg2 b72) (neg2 b70) b18
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b34 : ¬ v 34 := u9x2 (d19372 v h) b157 b156 b78 b80 b79 b154 (neg2 b158) b101
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d20099 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 44 ∨ ¬ v 158 ∨ v 203 ∨ v 239 ∨ v 131 ∨ v 237 ∨ v 129 ∨ v 201 ∨ v 28 ∨ ¬ v 77 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d20100 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1464 (neg2 b73) b78 b79 (neg2 b76)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b2 : ¬ v 2 := u7x0 (d20095 v h) b79 b75 (neg2 b76) b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b80 : ¬ v 80 := u7x0 (d20097 v h) b79 b75 (neg2 b76) b41 b74 b18
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b43 : v 43 := u14x0 (d20098 v h) b33 b80 b2 b79 b78 (neg2 b73) b157 b19 b6 (neg2 b72) b154 b101 b18
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b87 : ¬ v 87 := u12x0 (d20099 v h) b44 (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d20101 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 43 ∨ ¬ v 4 ∨ v 21 ∨ ¬ v 10 ∨ ¬ v 73 ∨ v 126 ∨ v 234 ∨ v 198 ∨ v 124 ∨ v 196 ∨ v 19 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b45 : v 45 := u11x1 (d20088 v h) (neg2 b87) b43 b21 (neg2 b73) b126 b234 b198 b124 b196 b19
  have b42 : v 42 := u11x1 (d20091 v h) (neg2 b87) b43 (neg2 b73) b126 b234 b198 b124 b196 b19 b18
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d20102 (v : Nat → Prop) (h : Inputs v) : v 161 ∨ v 281 ∨ ¬ v 4 ∨ v 206 ∨ v 242 ∨ v 156 ∨ v 243 ∨ v 207 ∨ ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 76 ∨ v 162 ∨ v 160 ∨ v 19 ∨ v 85 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b161 : ¬ v 161 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b86 : v 86 := u7x3 (d20000 v h) (neg2 b76) b161 b156 b19 b85 b18
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b244 : ¬ v 244 := u5x2 (d17294 v h) b45 (neg2 b86) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17246 v h) b45 (neg2 b86) b207 b206
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

theorem d20103 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b79 : v 79 := u6x0 (d20100 v h) b75 (neg2 b76) b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b69 : ¬ v 69 := u5x2 (d15697 v h) (neg2 b70) (neg2 b72) b19 b6
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b161 : v 161 := u17x0 (d20102 v h) b281 (neg2 b4) b206 b242 b156 b243 b207 (neg2 b10) (neg2 b73) (neg2 b76) b162 b160 b19 b85 b101 b18
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b43 : v 43 := u13x1 (d20101 v h) (neg2 b87) (neg2 b4) b21 (neg2 b10) (neg2 b73) b126 b234 b198 b124 b196 b19 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b32 : v 32 := u5x4 h.g14.c1622 b26 b69 b30 (neg2 b79)
  have b11 : v 11 := u6x5 (d13553 v h) b12 b174 b246 b210 (neg2 b72)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g17.c2188 b42 b69 b46 b71 b48

theorem d20104 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b26 : ¬ v 26 := u6x0 (d20086 v h) b75 (neg2 b76) b41 b74 b18
  have b79 : v 79 := u6x0 (d20100 v h) b75 (neg2 b76) b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b4 : v 4 := u7x0 (d20057 v h) b120 b156 b118 (neg2 b72) b154 (neg2 b70)
  have b2 : ¬ v 2 := u6x0 (d20103 v h) b75 (neg2 b76) b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b136 : ¬ v 136 := u5x2 (d17134 v h) b45 (neg2 b86) b135 b134
  have b244 : ¬ v 244 := u5x2 (d17294 v h) b45 (neg2 b86) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17246 v h) b45 (neg2 b86) b207 b206
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b283 : v 283 := u5x3 (d16922 v h) b244 (neg2 b73) b282 b281
  exact u2x2 h.g46.c6611 (neg2 b283) b208

theorem d20105 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b69 : ¬ v 69 := u5x2 (d15697 v h) (neg2 b70) (neg2 b72) b19 b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b75 : v 75 := u5x0 (d20104 v h) (neg2 b76) b41 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b73 : ¬ v 73 := u8x2 (d18522 v h) (neg2 b72) (neg2 b75) b160 b124 b196 b19 b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1619 b26 b69 b30 b71
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b256 : ¬ v 256 := u4x1 (d17313 v h) b15 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d20106 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 26 ∨ v 75 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b43 : v 43 := u9x0 (d20085 v h) (neg2 b158) (neg2 b87) (neg2 b73) b19 b6 (neg2 b72) (neg2 b70) b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b189 : v 189 := u7x4 (d18526 v h) (neg2 b27) (neg2 b25) b33 b76 (neg2 b3) b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b45 : v 45 := u5x1 (d17045 v h) (neg2 b244) (neg2 b87) b348 b349
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b14 : v 14 := u5x0 h.g43.c5847 b122 b47 b194 b230
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b283 : v 283 := u6x4 (d16923 v h) (neg2 b252) b23 (neg2 b73) b282 b281
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b199 : ¬ v 199 := u3x1 h.g47.c6614 (neg2 b283) b19
  exact u5x5 h.g43.c5965 b23 b39 b163 b199 (neg2 b252)

theorem d20107 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 10 ∨ v 75 ∨ v 76 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d20108 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 43 ∨ v 75 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b33 : ¬ v 33 := u8x0 (d20107 v h) (neg2 b10) b75 b76 (neg2 b27) (neg2 b3) (neg2 b25) b74
  have b26 : ¬ v 26 := u6x1 (d20106 v h) b33 b75 b41 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b4 : ¬ v 4 := u13x2 (d20101 v h) (neg2 b87) b43 b21 (neg2 b10) (neg2 b73) b126 b234 b198 b124 b196 b19 b18
  have b158 : ¬ v 158 := u9x1 (d20085 v h) b43 (neg2 b87) (neg2 b73) b19 b6 (neg2 b72) (neg2 b70) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b2 : ¬ v 2 := u11x2 (d20087 v h) b4 b43 b26 b112 (neg2 b10) (neg2 b73) b157 b41 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d20109 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 75 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b33 : ¬ v 33 := u8x0 (d20107 v h) (neg2 b10) b75 b76 (neg2 b27) (neg2 b3) (neg2 b25) b74
  have b189 : v 189 := u7x4 (d18526 v h) (neg2 b27) (neg2 b25) b33 b76 (neg2 b3) b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b26 : ¬ v 26 := u6x1 (d20106 v h) b33 b75 b41 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b87 : ¬ v 87 := u6x0 (d20108 v h) b43 b75 b41 b74 b18
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u13x1 (d18510 v h) b43 (neg2 b158) (neg2 b73) b26 b19 b6 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b2 : ¬ v 2 := u8x3 (d18480 v h) b75 (neg2 b4) b43 b26 b6 b74 b76
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b34 : ¬ v 34 := u12x1 (d18517 v h) b43 b2 (neg2 b73) b26 (neg2 b27) (neg2 b25) b74 b33 b76 (neg2 b3) b18
  exact u8x8 (d18650 v h) b230 b42 b34 b122 (neg2 b158) b6 b43 b18

theorem d20110 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 75 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u5x0 (d20109 v h) b75 b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b33 : ¬ v 33 := u8x0 (d20107 v h) (neg2 b10) b75 b76 (neg2 b27) (neg2 b3) (neg2 b25) b74
  have b26 : ¬ v 26 := u6x1 (d20106 v h) b33 b75 b41 b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b4 : v 4 := u11x2 (d19822 v h) (neg2 b27) b118 (neg2 b2) b26 (neg2 b43) (neg2 b25) b74 b18 b76 (neg2 b3)
  exact u8x8 (d20008 v h) (neg2 b2) (neg2 b43) b76 b75 b6 b26 (neg2 b4) b74

theorem d20111 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 230 ∨ v 122 ∨ ¬ v 43 ∨ v 110 ∨ v 349 ∨ v 26 ∨ v 112 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 72 ∨ v 348 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : v 20 := u5x0 (d17375 v h) (neg2 b73) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b240 : ¬ v 240 := u5x0 (d17043 v h) b44 (neg2 b87) b348 b349
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b194 : v 194 := u5x3 h.g38.c4953 b8 b122 b44 b230
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g36.c4540 b26 b132 (neg2 b158) (neg2 b194) b240

theorem d20112 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 4 ∨ v 156 ∨ ¬ v 158 ∨ v 274 ∨ ¬ v 43 ∨ v 349 ∨ v 377 ∨ v 275 ∨ ¬ v 10 ∨ ¬ v 5 ∨ v 154 ∨ v 376 ∨ v 348 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b45 : v 45 := u5x1 (d17045 v h) (neg2 b244) (neg2 b87) b348 b349
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u5x2 (d17091 v h) (neg2 b252) b47 b376 b377
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d20114 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 87 ∨ ¬ v 244 ∨ v 321 ∨ v 377 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b86 : ¬ v 86 := u5x2 (d16997 v h) (neg2 b244) b45 b320 b321
  have b88 : ¬ v 88 := u5x2 (d17094 v h) (neg2 b244) b45 b376 b377
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d20115 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u5x1 h.g10.c1112 b6 b74 b75 (neg2 b72)
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b33 : ¬ v 33 := u8x0 (d20107 v h) (neg2 b10) b75 b76 (neg2 b27) (neg2 b3) (neg2 b25) b74
  have b189 : v 189 := u7x4 (d18526 v h) (neg2 b27) (neg2 b25) b33 b76 (neg2 b3) b18
  have b26 : ¬ v 26 := u6x1 (d20106 v h) b33 b75 b41 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b43 : v 43 := u5x0 (d20109 v h) b75 b41 b74 b18
  have b2 : ¬ v 2 := u5x0 (d20110 v h) b75 b41 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u16x0 (d20111 v h) b230 b122 (neg2 b43) b110 b349 b26 b112 (neg2 b73) (neg2 b5) (neg2 b27) (neg2 b72) b348 (neg2 b17) (neg2 b3) (neg2 b70)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b87 : ¬ v 87 := u15x0 (d20112 v h) (neg2 b4) b156 (neg2 b158) b274 (neg2 b43) b349 b377 b275 (neg2 b10) (neg2 b5) b154 b376 b348 b101
  have b45 : v 45 := u6x0 (d20114 v h) b87 (neg2 b244) b321 b377 b41
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b45)
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b31 : ¬ v 31 := u9x0 (d18506 v h) (neg2 b88) b261 (neg2 b5) (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b70) (neg2 b3)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b30 : ¬ v 30 := u8x0 (d18492 v h) b230 b194 b122 (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b3)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  exact u5x5 h.g14.c1679 b26 b29 b30 b31 b32

theorem d20116 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b72 : v 72 := u4x0 (d20031 v h) b41 b74 b18
  have b27 : v 27 := u4x0 (d20084 v h) b41 b74 b18
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b76 : ¬ v 76 := u4x0 (d20105 v h) b41 b74 b18
  have b75 : v 75 := u4x0 (d20115 v h) b41 b74 b18
  have b73 : ¬ v 73 := u8x2 (d18522 v h) (neg2 b72) (neg2 b75) b160 b124 b196 b19 b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b49 : ¬ v 49 := u8x0 (d17421 v h) (neg2 b25) (neg2 b27) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20117 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 76 ∨ ¬ v 71 ∨ v 154 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  exact u7x7 (d19910 v h) (neg2 b76) (neg2 b71) (neg2 b26) b4 b154 b74 b18

theorem d20118 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 72 ∨ v 69 ∨ ¬ v 73 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b71 : v 71 := u7x2 (d15870 v h) (neg2 b41) b18 b72 b69 (neg2 b25) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b26 : ¬ v 26 := u6x0 (d20117 v h) (neg2 b76) (neg2 b71) b154 b74 b18
  have b47 : ¬ v 47 := u9x0 (d19678 v h) (neg2 b73) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b46 : ¬ v 46 := u8x0 (d19646 v h) b72 (neg2 b17) (neg2 b41) b26 b69 (neg2 b25) b18
  have b4 : v 4 := u7x2 (d19932 v h) (neg2 b76) b26 b72 b154 b74 b18
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d20119 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 6 ∨ v 75 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u7x2 (d18643 v h) b75 b6 (neg2 b25) b74 b76 (neg2 b3)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d20120 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : v 76 := u8x0 (d20119 v h) b6 b75 (neg2 b41) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b72 : v 72 := u6x1 (d20118 v h) (neg2 b76) b69 (neg2 b73) b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b71 : ¬ v 71 := u6x2 (d20117 v h) (neg2 b26) (neg2 b76) b154 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b27 : v 27 := u5x0 h.g15.c1754 b29 b30 b75 b32
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b87 : ¬ v 87 := u11x0 (d20088 v h) b45 b43 b21 (neg2 b73) b126 b234 b198 b124 b196 b19
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20121 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d20120 v h) b6 b75 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : v 76 := u8x0 (d20119 v h) b6 b75 (neg2 b41) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b72 : v 72 := u6x1 (d20118 v h) (neg2 b76) b69 (neg2 b73) b74 b18
  have b10 : v 10 := u5x1 h.g11.c1166 b6 b74 b75 (neg2 b72)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b27 : v 27 := u12x4 (d20055 v h) b6 (neg2 b76) b75 b78 (neg2 b72) b85 (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b87 : ¬ v 87 := u11x0 (d20088 v h) b45 b43 b21 (neg2 b73) b126 b234 b198 b124 b196 b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20122 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b76 : v 76 := u8x0 (d20119 v h) b6 b75 (neg2 b41) (neg2 b3) (neg2 b25) (neg2 b70) b74
  have b72 : v 72 := u6x1 (d20118 v h) (neg2 b76) b69 (neg2 b73) b74 b18
  have b26 : ¬ v 26 := u5x0 (d20120 v h) b6 b75 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b43 : v 43 := u5x0 (d20121 v h) b6 b75 b74 b18
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b80 : ¬ v 80 := u8x5 (d16085 v h) b75 (neg2 b72) b74 b27 (neg2 b3) (neg2 b25) b6
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  exact u8x8 (d19104 v h) b78 b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)

theorem d20125 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 26 ∨ ¬ v 76 ∨ ¬ v 73 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  exact u11x11 (d19098 v h) b4 b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b41) (neg2 b76) (neg2 b3) (neg2 b70) b18

theorem d20126 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 76 ∨ v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : v 6 := u4x0 (d20122 v h) b75 b74 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u6x0 (d20125 v h) (neg2 b26) (neg2 b76) (neg2 b73) b74 b18
  have b161 : v 161 := u7x1 (d20000 v h) (neg2 b76) b156 b86 b19 b85 b18
  have b120 : v 120 := u8x1 (d19805 v h) (neg2 b76) b156 b118 b4 b154 (neg2 b70) b18
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  exact u3x3 h.g23.c3247 (neg2 b120) (neg2 b87) b42

theorem d20127 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : v 6 := u4x0 (d20122 v h) b75 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b26 : ¬ v 26 := u5x0 (d20126 v h) (neg2 b76) b75 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x1 (d19225 v h) b78 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b4 : v 4 := u10x6 (d16167 v h) b107 b43 b27 b110 b106 (neg2 b70) b26 (neg2 b80) b118
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d20128 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b6 : v 6 := u4x0 (d20122 v h) b75 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b76 : ¬ v 76 := u4x0 (d20127 v h) b75 b74 b18
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d20129 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 73 ∨ v 6 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b4 : v 4 := u8x4 (d19805 v h) (neg2 b76) b120 b156 b118 b154 (neg2 b70) b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1404 b18 (neg2 b73) (neg2 b75) (neg2 b76)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b69 : v 69 := u6x2 (d20118 v h) (neg2 b76) b72 (neg2 b73) b74 b18
  have b107 : v 107 := u4x1 (d17356 v h) b106 b6 (neg2 b69)
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b77 : ¬ v 77 := u5x1 h.g14.c1644 b26 b30 b71 b72
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  exact u7x7 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)

theorem d20130 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 6 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b4 : v 4 := u8x4 (d19805 v h) (neg2 b76) b120 b156 b118 b154 (neg2 b70) b18
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b72 : v 72 := u6x0 (d20129 v h) (neg2 b73) b6 (neg2 b76) b74 b18
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  exact u10x10 (d20062 v h) (neg2 b73) b43 b6 (neg2 b76) (neg2 b75) b26 b27 (neg2 b72) b74 b18

theorem d20131 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 26 ∨ v 71 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : v 69 := u7x4 (d15870 v h) (neg2 b41) b18 b71 b72 (neg2 b25) (neg2 b17)
  have b118 : ¬ v 118 := u7x0 (d19866 v h) b71 (neg2 b26) b4 b72 (neg2 b17) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  exact u8x8 (d19805 v h) (neg2 b76) b120 b156 b118 b4 b154 (neg2 b70) b18

theorem d20132 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u5x0 (d20130 v h) b6 (neg2 b76) b74 b18
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b72 : v 72 := u6x0 (d20131 v h) (neg2 b26) b71 (neg2 b76) b74 b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b27 : ¬ v 27 := u13x0 (d19453 v h) b162 b126 b234 b198 b196 b124 (neg2 b2) b160 (neg2 b17) (neg2 b26) (neg2 b25) b106
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b80 : ¬ v 80 := u5x4 h.g14.c1687 b27 b73 b74 b31
  have b77 : v 77 := u7x5 (d19095 v h) b79 b80 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b78 : v 78 := u7x2 (d16043 v h) (neg2 b41) (neg2 b3) (neg2 b70) b79 b80 (neg2 b17)
  have b180 : ¬ v 180 := u5x2 (d17203 v h) (neg2 b77) b31 b178 b179
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d20133 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 6 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d20132 v h) b6 (neg2 b76) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b73 : ¬ v 73 := u5x0 (d20130 v h) b6 (neg2 b76) b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b19 : v 19 := u8x0 (d17479 v h) (neg2 b69) b160 b124 b196 b6 (neg2 b75) (neg2 b76)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b8 : v 8 := u11x3 (d17909 v h) (neg2 b69) (neg2 b25) b27 b43 (neg2 b41) (neg2 b70) b74 b79 b73 (neg2 b3)
  have b4 : v 4 := u12x0 (d18015 v h) b43 (neg2 b69) b228 b192 b120 (neg2 b70) b193 b121 b229 b118 b6
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  exact u4x4 (d17369 v h) b7 b110 b111 b112

theorem d20134 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : ¬ v 73 := u5x0 (d20130 v h) b6 (neg2 b76) b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b26 : ¬ v 26 := u5x0 (d20132 v h) b6 (neg2 b76) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b69 : ¬ v 69 := u5x0 (d20133 v h) b6 (neg2 b76) b74 b18
  have b72 : v 72 := u7x3 (d15870 v h) (neg2 b41) b18 b71 b69 (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b29 : ¬ v 29 := u7x0 (d20083 v h) (neg2 b75) (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b14 : v 14 := u5x3 h.g10.c1118 b6 b73 b74 (neg2 b72)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1673 b26 b29 b30 b71
  have b80 : ¬ v 80 := u5x4 h.g14.c1672 b26 b29 b30 b71
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b79 : v 79 := u7x4 (d16043 v h) (neg2 b41) (neg2 b3) b78 (neg2 b70) b80 (neg2 b17)
  have b43 : v 43 := u5x0 h.g18.c2257 b73 b74 b47 b48
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d20135 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20134 v h) (neg2 b76) b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b4 : v 4 := u8x4 (d19805 v h) (neg2 b76) b120 b156 b118 b154 (neg2 b70) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b26 : ¬ v 26 := u4x3 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b79 : ¬ v 79 := u5x4 (d17743 v h) b19 b5 b27 (neg2 b76)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b77 : v 77 := u7x5 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  exact u6x6 (d17172 v h) (neg2 b77) b27 (neg2 b163) b161 b162 b160

theorem d20136 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20134 v h) (neg2 b76) b74 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b85 : v 85 := u7x5 (d20000 v h) (neg2 b76) b161 b156 b86 b19 b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b154 : v 154 := u8x5 (d19805 v h) (neg2 b76) b120 b156 b118 b4 (neg2 b70) b18
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d20137 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b6 : v 6 := u4x0 (d20134 v h) (neg2 b76) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b73 : ¬ v 73 := u4x0 (d20135 v h) (neg2 b76) b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b26 : ¬ v 26 := u4x0 (d20136 v h) (neg2 b76) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b118 : ¬ v 118 := u6x0 (d20059 v h) (neg2 b75) b26 b27 b74 b18
  have b77 : v 77 := u7x5 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b80 : v 80 := u7x5 (d16043 v h) (neg2 b41) (neg2 b3) b78 (neg2 b70) b79 (neg2 b17)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b4 : v 4 := u8x4 (d19805 v h) (neg2 b76) b120 b156 b118 b154 (neg2 b70) b18
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b144 : ¬ v 144 := u3x1 h.g45.c6436 (neg2 b261) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b85 : v 85 := u9x6 (d19974 v h) b5 (neg2 b76) (neg2 b6) b43 b27 (neg2 b4) b74 b18
  have b216 : ¬ v 216 := u5x2 (d17262 v h) (neg2 b85) b47 b214 b215
  have b252 : ¬ v 252 := u5x2 (d17309 v h) (neg2 b85) b47 b251 b250
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20139 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 27 ∨ v 46 ∨ v 72 ∨ v 6 ∨ v 42 ∨ v 76 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d20140 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 46 ∨ v 74 ∨ v 72 ∨ v 6 ∨ v 42 ∨ v 76 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u11x0 (d20139 v h) b27 b46 b72 b6 b42 b76 (neg2 b41) (neg2 b3) (neg2 b25) b74
  have b71 : ¬ v 71 := u5x3 h.g11.c1141 b6 (neg2 b69) b74 b76
  have b14 : v 14 := u5x3 h.g11.c1144 b6 (neg2 b69) b74 b76
  have b45 : v 45 := u5x1 h.g17.c2240 b42 b46 b71 b72
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  exact u5x5 h.g15.c1740 b27 b29 b74 b31 b76

theorem d20141 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 6 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b27 : v 27 := u10x0 (d20140 v h) b46 b74 b72 b6 b42 b76 (neg2 b41) (neg2 b3) (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : ¬ v 88 := u12x1 (d18639 v h) b42 b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20142 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : ¬ v 73 := u5x0 (d20141 v h) b6 (neg2 b26) b74 b18
  have b27 : v 27 := u7x2 (d18630 v h) b73 b6 (neg2 b25) b74 b76 (neg2 b3)
  have b43 : v 43 := u7x2 (d18087 v h) b76 b74 (neg2 b41) b6 b73 (neg2 b3)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d20143 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : v 6 := u4x0 (d20142 v h) (neg2 b26) b74 b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b81 : v 81 := u13x9 (d18561 v h) b42 (neg2 b5) (neg2 b2) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b35 : v 35 := u4x3 (d17359 v h) b106 b107 (neg2 b81)
  exact u4x4 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d20144 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 79 ∨ ¬ v 73 ∨ v 19 ∨ v 27 ∨ v 160 ∨ ¬ v 75 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b80 : v 80 := u7x1 (d19095 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  exact u10x10 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124

theorem d20145 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b6 : v 6 := u4x0 (d20142 v h) (neg2 b26) b74 b18
  have b73 : v 73 := u7x5 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b77 : v 77 := u11x0 (d20144 v h) b79 (neg2 b73) b19 b27 b160 (neg2 b75) (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b85 : ¬ v 85 := u5x1 h.g17.c2219 b42 b46 b47 b72
  have b261 : ¬ v 261 := u10x0 (d18441 v h) b85 b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  exact u9x9 (d20082 v h) b23 (neg2 b73) b180 b143 b215 b251 b250 b214 b142

theorem d20146 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b6 : v 6 := u4x0 (d20142 v h) (neg2 b26) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b73 : v 73 := u7x5 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b107 : ¬ v 107 := u4x0 (d20145 v h) (neg2 b26) b74 b18
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b2 : ¬ v 2 := u5x1 (d20143 v h) b107 (neg2 b26) b74 b18
  have b79 : v 79 := u11x1 (d20144 v h) b77 (neg2 b73) b19 b27 b160 (neg2 b75) (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b71 : v 71 := u5x3 h.g17.c2240 b42 b45 b46 b72
  exact u10x10 (d19757 v h) (neg2 b73) b46 b12 b122 b193 b229 (neg2 b71) b4 (neg2 b70) b18

theorem d20147 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 27 ∨ ¬ v 73 ∨ v 6 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b26 : ¬ v 26 := u3x0 (d20146 v h) b74 b18
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b4 : v 4 := u8x3 (d19933 v h) b6 b27 b26 b72 b154 b74 b18
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  exact u10x10 (d20140 v h) b27 b46 b74 b72 b6 b42 b76 (neg2 b41) (neg2 b3) (neg2 b25)

theorem d20148 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 73 ∨ v 6 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b72 : v 72 := u6x0 (d20147 v h) b27 (neg2 b73) b6 b74 b18
  have b29 : ¬ v 29 := u7x0 (d20083 v h) (neg2 b75) (neg2 b72) (neg2 b17) (neg2 b3) (neg2 b25) (neg2 b70)
  have b19 : v 19 := u8x6 (d18522 v h) (neg2 b72) (neg2 b75) (neg2 b73) b160 b124 b196 b6
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d20150 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 30 ∨ v 72 ∨ v 78 ∨ v 26 ∨ ¬ v 75 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u7x4 (d16043 v h) (neg2 b41) (neg2 b3) b78 (neg2 b70) b80 (neg2 b17)
  have b77 : v 77 := u8x6 (d19165 v h) b78 b80 (neg2 b41) (neg2 b75) (neg2 b17) (neg2 b3) (neg2 b70)
  exact u5x5 h.g14.c1647 b26 (neg2 b77) b30 (neg2 b79) b72

theorem d20151 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 73 ∨ v 6 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u3x0 (d20146 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : v 27 := u5x0 (d20148 v h) (neg2 b73) b6 b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b80 : v 80 := u10x0 (d20150 v h) b30 b72 b78 b26 (neg2 b75) (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b71 : ¬ v 71 := u9x0 (d16161 v h) (neg2 b27) (neg2 b70) b4 b26 (neg2 b80) (neg2 b25) b118 b6
  have b69 : ¬ v 69 := u12x2 (d18015 v h) b4 b43 b228 b192 b120 (neg2 b70) b193 b121 b229 b118 b6
  exact u7x7 (d15870 v h) (neg2 b41) b18 b71 b72 b69 (neg2 b25) (neg2 b17)

theorem d20152 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 6 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b26 : ¬ v 26 := u3x0 (d20146 v h) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b27 : v 27 := u5x0 (d20148 v h) (neg2 b73) b6 b74 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b80 : v 80 := u10x0 (d20150 v h) b30 b72 b78 b26 (neg2 b75) (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b4 : v 4 := u5x0 (d20151 v h) (neg2 b73) b6 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u11x11 (d18646 v h) b19 (neg2 b4) (neg2 b261) (neg2 b75) (neg2 b73) b6 b43 b74 b76 (neg2 b3) b18

theorem d20153 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b73 : ¬ v 73 := u4x0 (d20152 v h) b6 b74 b18
  have b27 : v 27 := u7x2 (d18630 v h) b73 b6 (neg2 b25) b74 b76 (neg2 b3)
  have b43 : v 43 := u7x2 (d18087 v h) b76 b74 (neg2 b41) b6 b73 (neg2 b3)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d20154 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b6 : v 6 := u3x0 (d20153 v h) b74 b18
  have b73 : v 73 := u7x5 (d12203 v h) (neg2 b41) (neg2 b3) b76 b74 (neg2 b6) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20146 v h) b74 b18
  have b118 : ¬ v 118 := u4x0 (d19831 v h) b76 (neg2 b25) b18
  have b75 : v 75 := u3x0 (d20128 v h) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b42 : v 42 := u13x1 (d18589 v h) (neg2 b261) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d20155 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr z)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b3 : v 3 := u3x0 (d19710 v h) b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u3x0 (d20116 v h) b74 b18
  have b76 : ¬ v 76 := u3x0 (d20137 v h) b74 b18
  have b26 : ¬ v 26 := u3x0 (d20146 v h) b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b6 : v 6 := u3x0 (d20153 v h) b74 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b80 : ¬ v 80 := u3x0 (d20154 v h) b74 b18
  have b79 : v 79 := u7x4 (d16043 v h) (neg2 b41) (neg2 b3) b78 (neg2 b70) b80 (neg2 b17)
  have b77 : v 77 := u8x5 (d18718 v h) b80 b78 (neg2 b6) b27 b43 (neg2 b70) b106
  exact u5x5 h.g15.c1710 b27 (neg2 b77) b74 (neg2 b79) b76

theorem d20156 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1702 b27 b73 (neg2 b79) (neg2 b80)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : ¬ v 189 := u6x4 (d17594 v h) b25 b188 b116 b33 (neg2 b79)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u6x0 (d18185 v h) (neg2 b29) b153 (neg2 b30) (neg2 b2) b189
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d20157 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 126 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 19 ∨ v 118 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 121 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b161 : v 161 := u11x9 (d15836 v h) b19 b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b6
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d20158 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 118 ∨ v 72 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b156 : ¬ v 156 := u13x0 (d20157 v h) b126 b198 b234 b162 b19 b118 b43 (neg2 b26) (neg2 b27) b121 b6 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b161 : v 161 := u7x1 (d20000 v h) (neg2 b76) b156 b86 b19 b85 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20159 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 72 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b19 : v 19 := u10x0 (d20158 v h) b118 b72 b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b71 : v 71 := u7x0 (d15821 v h) b34 (neg2 b35) (neg2 b19) b18 b72 b70
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d20160 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b33 : ¬ v 33 := u4x1 (d17772 v h) (neg2 b118) (neg2 b101) (neg2 b3)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d20161 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 19 ∨ ¬ v 4 ∨ v 43 ∨ v 127 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u7x6 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  exact u4x4 (d8046 v h) b25 b57 b41 b49

theorem d20162 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : v 4 := u9x0 (d20159 v h) b72 b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b19 : v 19 := u10x0 (d20158 v h) b118 b72 b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b71 : v 71 := u7x0 (d15821 v h) b34 (neg2 b35) (neg2 b19) b18 b72 b70
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b122 : v 122 := u9x0 (d20161 v h) (neg2 b19) (neg2 b4) b43 b127 b6 b25 b41 b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b23 : v 23 := u5x3 h.g12.c1425 b18 b21 (neg2 b74) (neg2 b76)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b31 : ¬ v 31 := u4x3 h.g4.c381 (neg2 b19) (neg2 b23) (neg2 b27)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b68 : v 68 := u5x4 h.g13.c1578 b25 b29 b66 b31
  have b162 : v 162 := u5x3 (d17168 v h) b5 (neg2 b163) b161 b160
  exact u3x3 h.g26.c3516 (neg2 b162) (neg2 b68) b5

theorem d20163 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : v 72 := u8x0 (d20162 v h) b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b156 : ¬ v 156 := u13x0 (d20157 v h) b126 b198 b234 b162 b19 b118 b43 (neg2 b26) (neg2 b27) b121 b6 b18
  have b75 : ¬ v 75 := u8x6 (d17479 v h) b19 (neg2 b69) b160 b124 b196 b6 (neg2 b76)
  have b161 : v 161 := u7x1 (d20000 v h) (neg2 b76) b156 b86 b19 b85 b18
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b42 : v 42 := u10x1 (d18319 v h) (neg2 b72) b197 b233 b125 b124 b196 b6 (neg2 b69) b18
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c543 (neg2 b26) (neg2 b42) (neg2 b46)
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d20164 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 4 ∨ ¬ v 19 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b29 : ¬ v 29 := u4x3 h.g4.c379 (neg2 b19) (neg2 b21) (neg2 b27)
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20165 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 19 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b156 : ¬ v 156 := u9x0 (d20164 v h) b4 (neg2 b19) b66 (neg2 b27) (neg2 b76) b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d20166 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b72 : v 72 := u8x0 (d20162 v h) b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b19 : v 19 := u8x0 (d20163 v h) b43 (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b4 : v 4 := u10x0 (d20165 v h) b34 (neg2 b35) (neg2 b19) b66 (neg2 b27) (neg2 b76) b25 b41 b18
  have b122 : v 122 := u9x0 (d20161 v h) (neg2 b19) (neg2 b4) b43 b127 b6 b25 b41 b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  have b67 : v 67 := u8x2 (d18024 v h) b68 b66 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d20167 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 72 ∨ v 42 ∨ ¬ v 43 ∨ v 66 ∨ ¬ v 27 ∨ v 70 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b45 : v 45 := u5x1 h.g17.c2225 b42 b70 (neg2 b87) b72
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20168 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 19 ∨ ¬ v 76 ∨ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20169 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 10 ∨ v 22 ∨ v 122 ∨ v 192 ∨ v 228 ∨ v 5 ∨ ¬ v 76 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b163 : ¬ v 163 := u5x2 h.g36.c4700 b6 b122 b194 b230
  have b274 : v 274 := u7x1 (d18400 v h) b5 b163 (neg2 b158) b22 (neg2 b74) b18
  have b172 : ¬ v 172 := u5x2 h.g40.c5188 b10 b122 b194 b230
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d20170 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b43 : v 43 := u7x0 (d20166 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u8x6 (d17479 v h) b19 (neg2 b69) b160 b124 b196 b6 (neg2 b76)
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b72 : v 72 := u10x1 (d20167 v h) (neg2 b87) b42 (neg2 b43) b66 (neg2 b27) b70 b25 b41 b18
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b71 : ¬ v 71 := u8x0 (d18324 v h) (neg2 b72) b42 b124 b196 b6 (neg2 b69) b18
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b4 : v 4 := u10x0 (d20169 v h) b10 b22 b122 b192 b228 b5 (neg2 b76) b6 b18
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d20171 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 19 ∨ v 42 ∨ ¬ v 43 ∨ v 66 ∨ ¬ v 27 ∨ ¬ v 76 ∨ v 70 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b87 : ¬ v 87 := u10x0 (d20167 v h) b72 b42 (neg2 b43) b66 (neg2 b27) b70 b25 b41 b18
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b37 : v 37 := u5x1 h.g16.c1900 b34 b70 (neg2 b83) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b35) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b23 : v 23 := u5x3 h.g12.c1425 b18 b21 (neg2 b74) (neg2 b76)
  have b47 : v 47 := u5x3 h.g17.c2228 b42 b45 b70 b72
  exact u4x4 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43) (neg2 b47)

theorem d20172 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b43 : v 43 := u7x0 (d20166 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b19 : v 19 := u7x0 (d20170 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b72 : v 72 := u13x0 (d20171 v h) b34 (neg2 b35) (neg2 b19) b42 (neg2 b43) b66 (neg2 b27) (neg2 b76) b70 b25 b41 b18
  have b4 : v 4 := u10x0 (d20165 v h) b34 (neg2 b35) (neg2 b19) b66 (neg2 b27) (neg2 b76) b25 b41 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  exact u6x6 (d7684 v h) (neg2 b79) b211 b247 b175 b30 b11

theorem d20173 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b43 : v 43 := u7x0 (d20166 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b19 : v 19 := u7x0 (d20170 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b4 : v 4 := u10x0 (d20165 v h) b34 (neg2 b35) (neg2 b19) b66 (neg2 b27) (neg2 b76) b25 b41 b18
  have b72 : v 72 := u13x0 (d20171 v h) b34 (neg2 b35) (neg2 b19) b42 (neg2 b43) b66 (neg2 b27) (neg2 b76) b70 b25 b41 b18
  have b156 : ¬ v 156 := u7x0 (d20172 v h) (neg2 b26) (neg2 b76) b6 b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b68 : ¬ v 68 := u4x3 (d7890 v h) b75 b11 b5
  have b79 : ¬ v 79 := u6x0 (d7684 v h) b211 b247 b175 b30 b11
  have b67 : v 67 := u8x2 (d18024 v h) b68 b66 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d20174 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b27 : v 27 := u6x0 (d20156 v h) (neg2 b76) b6 b25 b41 b18
  have b26 : ¬ v 26 := u6x0 (d20173 v h) (neg2 b76) b6 b25 b41 b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b156 : ¬ v 156 := u6x0 (d19063 v h) b116 b111 b41 b25 b18
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b19 : v 19 := u5x1 (d20168 v h) b87 (neg2 b76) b85 b18
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b71 : v 71 := u5x3 h.g12.c1410 b18 b21 b70 (neg2 b76)
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b202 : ¬ v 202 := u3x0 h.g29.c3774 (neg2 b71) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d20175 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b189 : v 189 := u6x5 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b30) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  exact u6x6 (d17594 v h) b25 b188 b116 b33 (neg2 b189) (neg2 b79)

theorem d20177 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b189 : v 189 := u9x6 (d18342 v h) b75 (neg2 b26) (neg2 b27) b6 (neg2 b101) b76 (neg2 b3) b18
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b58 : v 58 := u5x4 h.g35.c4473 b18 b127 b42 b50
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d20178 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 35 ∨ ¬ v 88 ∨ v 233 ∨ v 197 ∨ ¬ v 21 ∨ ¬ v 75 ∨ v 43 ∨ v 196 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 76 ∨ v 6 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b12 : v 12 := u23x0 (d18285 v h) b194 b230 (neg2 b84) (neg2 b21) b158 (neg2 b42) b235 b199 b178 b43 (neg2 b88) b5 b233 b197 b196 b6 b73 (neg2 b2) (neg2 b74) b76 (neg2 b17) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b37)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  exact u16x16 (d18348 v h) (neg2 b88) (neg2 b163) (neg2 b121) (neg2 b12) (neg2 b35) b43 b22 (neg2 b75) (neg2 b26) b25 (neg2 b27) b6 (neg2 b74) b33 b76 b18

theorem d20179 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 72 ∨ v 19 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b75 : v 75 := u7x0 (d20177 v h) b43 (neg2 b26) b6 b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b4 : v 4 := u15x0 (d20178 v h) (neg2 b35) (neg2 b88) b233 b197 (neg2 b21) (neg2 b75) b43 b196 (neg2 b27) (neg2 b26) b76 b6 b25 b18
  have b14 : ¬ v 14 := u8x0 (d18482 v h) (neg2 b42) b235 b199 b127 (neg2 b4) (neg2 b17) (neg2 b3)
  have b12 : v 12 := u5x2 h.g11.c1189 b6 b10 b14 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  exact u8x8 (d18181 v h) (neg2 b88) b46 b43 b22 b5 b233 b197 b196

theorem d20180 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  exact u9x9 (d18273 v h) (neg2 b26) (neg2 b43) (neg2 b11) b127 b75 (neg2 b27) (neg2 b101) b76 b18

theorem d20181 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 19 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b43 : v 43 := u8x0 (d20179 v h) b72 b19 (neg2 b26) b6 b25 b41 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b87 : ¬ v 87 := u10x0 (d20167 v h) b72 b42 (neg2 b43) b66 (neg2 b27) b70 b25 b41 b18
  have b88 : v 88 := u7x1 (d18301 v h) b87 b5 b160 b154 (neg2 b74) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b75 : v 75 := u6x0 (d20180 v h) (neg2 b43) (neg2 b27) (neg2 b26) b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b22 : v 22 := u10x4 (d18353 v h) b196 b19 b18 b261 (neg2 b75) b5 b6 (neg2 b74) (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b71 : ¬ v 71 := u5x3 h.g10.c1132 b6 b73 b12 b76
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  exact u16x16 (d18364 v h) (neg2 b88) (neg2 b43) b23 b71 (neg2 b14) b12 (neg2 b22) (neg2 b75) (neg2 b26) b25 (neg2 b27) b70 b154 (neg2 b74) b118 b18

theorem d20182 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b43 : v 43 := u7x1 (d20177 v h) b75 (neg2 b26) b6 b25 b41 b18
  exact u9x9 (d18273 v h) (neg2 b26) (neg2 b43) (neg2 b11) b127 b75 (neg2 b27) (neg2 b101) b76 b18

theorem d20183 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 160 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u6x0 (d20182 v h) (neg2 b26) b6 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b72 : v 72 := u7x0 (d20181 v h) b19 (neg2 b26) b6 b25 b41 b18
  exact u8x8 (d18289 v h) (neg2 b72) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)

theorem d20184 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 19 ∨ ¬ v 75 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b24 : ¬ v 24 := u4x1 h.g4.c382 (neg2 b19) (neg2 b27) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d20185 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 32 ∨ ¬ v 44 ∨ v 377 ∨ ¬ v 240 ∨ ¬ v 189 ∨ v 156 ∨ v 5 ∨ ¬ v 26 ∨ v 25 ∨ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b168 : ¬ v 168 := u10x1 (d9089 v h) b28 b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b256 : ¬ v 256 := u3x1 h.g46.c6527 (neg2 b272) b32
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b88 : ¬ v 88 := u4x1 (d17090 v h) b256 b376 b377
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u6x6 (d16890 v h) (neg2 b74) b18 b157 b156 (neg2 b158) b154

theorem d20186 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 72 ∨ v 43 ∨ ¬ v 75 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d20187 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u6x0 (d20182 v h) (neg2 b26) b6 b25 b41 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b19 : v 19 := u7x0 (d20183 v h) b160 (neg2 b26) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b32 : ¬ v 32 := u6x0 (d20184 v h) (neg2 b19) (neg2 b75) (neg2 b27) (neg2 b26) b18
  have b72 : v 72 := u12x0 (d18358 v h) b32 b34 (neg2 b35) (neg2 b19) (neg2 b75) b66 b25 (neg2 b27) b70 (neg2 b74) b18
  have b42 : ¬ v 42 := u12x0 (d20185 v h) b32 (neg2 b44) b377 (neg2 b240) (neg2 b189) b156 b5 (neg2 b26) b25 b376 b18
  have b4 : v 4 := u6x0 (d20186 v h) (neg2 b72) b43 (neg2 b75) b6 b18
  have b122 : v 122 := u9x0 (d20161 v h) (neg2 b19) (neg2 b4) b43 b127 b6 b25 b41 b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b161 : ¬ v 161 := u11x0 (d18355 v h) (neg2 b84) b32 b34 (neg2 b35) b66 b5 b25 (neg2 b27) b70 b6
  exact u8x8 (d18182 v h) b88 b5 b161 b156 b160 b154 (neg2 b74) b18

theorem d20188 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u7x7 (d20183 v h) b19 b160 (neg2 b26) b6 b25 b41 b18

theorem d20189 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20175 v h) (neg2 b26) b6 b25 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b75 : v 75 := u6x0 (d20182 v h) (neg2 b26) b6 b25 b41 b18
  have b43 : v 43 := u6x0 (d20187 v h) (neg2 b26) b6 b25 b41 b18
  have b19 : v 19 := u6x0 (d20188 v h) (neg2 b26) b6 b25 b41 b18
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b20 : ¬ v 20 := u4x1 h.g5.c434 (neg2 b19) (neg2 b43) (neg2 b44)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d20190 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 26 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u8x8 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 (neg2 b79) b18

theorem d20191 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 58 ∨ ¬ v 44 ∨ ¬ v 240 ∨ v 315 ∨ v 275 ∨ ¬ v 46 ∨ v 43 ∨ ¬ v 27 ∨ ¬ v 78 ∨ v 26 ∨ v 6 ∨ v 313 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  have b176 : ¬ v 176 := u3x1 h.g46.c6542 (neg2 b274) b11
  have b153 : ¬ v 153 := u2x1 (d12943 v h) (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b204 : v 204 := u5x3 h.g35.c4530 b26 b132 b168 b58
  have b194 : ¬ v 194 := u5x3 h.g35.c4533 b26 b132 b168 b58
  have b230 : ¬ v 230 := u6x1 (d16984 v h) b26 b315 (neg2 b78) b314 b313
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  exact u4x4 h.g6.c518 (neg2 b27) (neg2 b28) (neg2 b35) (neg2 b36)

theorem d20192 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  exact u8x8 (d18370 v h) b79 b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20193 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 42 ∨ ¬ v 189 ∨ v 43 ∨ v 26 ∨ v 6 ∨ v 25 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 (d17600 v h) b25 b270 b272 (neg2 b189)

theorem d20194 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u7x3 (d17768 v h) b75 b41 b76 b6 b73 (neg2 b3)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b8 : ¬ v 8 := u4x0 h.g3.c300 (neg2 b12) (neg2 b44) (neg2 b46)
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b59 : v 59 := u7x1 (d17677 v h) b75 (neg2 b57) b76 b6 b73 (neg2 b3)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b42 : ¬ v 42 := u14x0 (d20191 v h) b58 (neg2 b44) (neg2 b240) b315 b275 (neg2 b46) b43 (neg2 b27) (neg2 b78) b26 b6 b313 (neg2 b2)
  have b122 : v 122 := u8x0 (d20193 v h) b42 (neg2 b189) b43 b26 b6 b25 b41
  have b50 : v 50 := u5x3 h.g36.c4581 b26 (neg2 b122) b42 b58
  have b204 : v 204 := u5x3 h.g36.c4575 b26 (neg2 b122) b42 b58
  have b4 : ¬ v 4 := u8x6 (d10787 v h) (neg2 b50) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) b76
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b163 : ¬ v 163 := u6x1 (d16916 v h) b6 b279 (neg2 b69) b277 b280
  have b158 : ¬ v 158 := u6x1 (d16919 v h) b4 b279 (neg2 b69) b277 b280
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20195 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b33 : ¬ v 33 := u7x3 (d17768 v h) b75 b41 b76 b6 b73 (neg2 b3)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b5 : ¬ v 5 := u7x0 (d20194 v h) b75 b43 b6 b25 b41 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b7 : ¬ v 7 := u4x0 h.g1.c132 (neg2 b11) (neg2 b44) (neg2 b46)
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  exact u3x3 h.g46.c6540 (neg2 b274) (neg2 b163) b5

theorem d20196 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 19 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b75 : v 75 := u6x0 (d20195 v h) b43 b6 b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b80 : v 80 := u7x0 (d18368 v h) b116 b26 b25 (neg2 b74) (neg2 b3) b18
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b122 : v 122 := u10x0 (d18389 v h) b127 b43 (neg2 b75) b26 b25 b6 (neg2 b74) (neg2 b3) b18
  exact u6x6 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b120 b118

theorem d20197 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 43 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b76 : ¬ v 76 := u5x0 (d20174 v h) b6 b25 b41 b18
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b33 : ¬ v 33 := u7x3 (d17768 v h) b75 b41 b76 b6 b73 (neg2 b3)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b314 : v 314 := u6x4 (d16982 v h) (neg2 b240) b28 b315 (neg2 b78) b313
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  have b158 : ¬ v 158 := u3x1 h.g49.c6870 (neg2 b314) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20198 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b156 : ¬ v 156 := u5x0 (d20192 v h) b26 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b43 : v 43 := u6x0 (d20196 v h) b19 b6 b25 b41 b18
  have b75 : v 75 := u6x0 (d20197 v h) (neg2 b43) b6 b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b80 : v 80 := u7x0 (d18368 v h) b116 b26 b25 (neg2 b74) (neg2 b3) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d20199 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  exact u7x7 (d18368 v h) b80 b116 b26 b25 (neg2 b74) (neg2 b3) b18

theorem d20200 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b156 : ¬ v 156 := u5x0 (d20192 v h) b26 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b19 : v 19 := u5x0 (d20198 v h) b6 b25 b41 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b75 : v 75 := u6x0 (d20195 v h) b43 b6 b25 b41 b18
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b116 : v 116 := u7x1 (d18368 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b79 : v 79 := u7x0 (d18386 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b72 : v 72 := u5x4 h.g12.c1412 b18 b21 b70 (neg2 b75)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d20201 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b26 : ¬ v 26 := u5x0 (d20189 v h) b6 b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b156 : ¬ v 156 := u5x0 (d20192 v h) b26 b25 b41 b18
  have b19 : v 19 := u5x0 (d20198 v h) b6 b25 b41 b18
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b43 : v 43 := u5x0 (d20200 v h) b6 b25 b41 b18
  have b75 : v 75 := u6x0 (d20197 v h) (neg2 b43) b6 b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b116 : v 116 := u7x1 (d18368 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b79 : v 79 := u7x0 (d18386 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b21 : ¬ v 21 := u4x1 h.g4.c379 (neg2 b19) (neg2 b27) (neg2 b29)
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b72 : v 72 := u5x4 h.g12.c1412 b18 b21 b70 (neg2 b75)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d20202 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 75 ∨ v 86 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b189 : v 189 := u6x5 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b30) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u6x6 (d17594 v h) b25 b188 b116 b33 (neg2 b189) (neg2 b79)

theorem d20203 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ v 43 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b27 : v 27 := u7x0 (d20202 v h) b75 b86 (neg2 b26) (neg2 b6) b25 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b161 : v 161 := u6x2 (d17895 v h) b19 (neg2 b163) b85 (neg2 b74) (neg2 b76)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b68 : v 68 := u7x1 (d17793 v h) b67 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b116 : ¬ v 116 := u7x2 (d18026 v h) b67 b66 b25 (neg2 b27) (neg2 b35) b33
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b188 : ¬ v 188 := u2x1 (d16352 v h) (neg2 b68)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b189 : ¬ v 189 := u6x4 (d17594 v h) b25 b188 b116 b33 (neg2 b79)
  exact u8x8 (d17948 v h) (neg2 b26) b67 (neg2 b11) b153 b25 (neg2 b27) (neg2 b35) b189

theorem d20204 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u7x0 (d20202 v h) b75 b86 (neg2 b26) (neg2 b6) b25 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u7x0 (d20203 v h) b75 b43 (neg2 b26) b25 b41 b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b58 : v 58 := u5x4 h.g35.c4473 b18 b127 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d20205 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 76 ∨ v 86 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b29 : v 29 := u6x2 (d12995 v h) b25 b110 (neg2 b80) b112 b66
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b189 : v 189 := u6x5 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b30) (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u6x6 (d17594 v h) b25 b188 b116 b33 (neg2 b189) (neg2 b79)

theorem d20206 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b75 : v 75 := u6x0 (d20204 v h) b43 (neg2 b26) b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u7x0 (d20000 v h) b161 b156 b86 b19 b85 b18
  have b27 : v 27 := u7x0 (d20205 v h) b76 b86 (neg2 b26) (neg2 b6) b25 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b67 : v 67 := u7x0 (d17793 v h) b68 (neg2 b35) b66 (neg2 b27) (neg2 b6) (neg2 b3)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b79 : ¬ v 79 := u6x5 (d17594 v h) b25 b188 b116 b33 (neg2 b189)
  exact u8x8 (d18370 v h) b79 b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20207 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 75 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b86 : v 86 := u7x2 (d20202 v h) b27 b75 (neg2 b26) (neg2 b6) b25 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x1 (d17108 v h) b116 b41 (neg2 b86)
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d20208 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u5x0 (d20206 v h) (neg2 b26) b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u6x0 (d20207 v h) b75 (neg2 b26) b25 b41 b18
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b76 : v 76 := u6x4 (d20180 v h) b75 (neg2 b43) (neg2 b27) (neg2 b26) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b79 : v 79 := u8x0 (d18370 v h) b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20209 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b75 : v 75 := u5x0 (d20208 v h) (neg2 b26) b25 b41 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b76 : ¬ v 76 := u7x0 (d20000 v h) b161 b156 b86 b19 b85 b18
  exact u7x7 (d20205 v h) b27 b76 b86 (neg2 b26) (neg2 b6) b25 b18

theorem d20210 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b43 : v 43 := u5x0 (d20206 v h) (neg2 b26) b25 b41 b18
  have b75 : v 75 := u5x0 (d20208 v h) (neg2 b26) b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b27 : v 27 := u5x0 (d20209 v h) (neg2 b26) b25 b41 b18
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16890 v h) (neg2 b74) b18 b156 (neg2 b158) b154
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b198 : v 198 := u5x3 (d17224 v h) b5 b196 (neg2 b199) b197
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b29 : ¬ v 29 := u4x1 h.g6.c547 (neg2 b27) (neg2 b43) (neg2 b45)
  have b79 : ¬ v 79 := u5x3 h.g13.c1575 b25 b29 b66 b68
  have b67 : v 67 := u5x3 h.g13.c1572 b25 b29 b66 b68
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d20211 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  exact u8x8 (d18370 v h) b79 b115 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20212 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 153 ∨ ¬ v 16 ∨ v 76 ∨ ¬ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b33 : v 33 := u6x1 (d18413 v h) (neg2 b74) b76 b189 (neg2 b3) b18
  exact u6x6 (d17512 v h) (neg2 b16) (neg2 b6) (neg2 b33) b153 b189 (neg2 b3)

theorem d20213 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 86 ∨ v 75 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20211 v h) b25 b41 b18
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b16 : v 16 := u5x4 h.g12.c1266 b8 b10 b12 b79
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b189 : v 189 := u6x0 (d20212 v h) b153 (neg2 b16) b76 (neg2 b6) b18
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d20214 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 153 ∨ v 80 ∨ v 76 ∨ ¬ v 6 ∨ v 77 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b33 : ¬ v 33 := u7x3 (d17672 v h) b153 b80 b77 (neg2 b6) b189 (neg2 b3)
  exact u6x6 (d18413 v h) (neg2 b74) b33 b76 b189 (neg2 b3) b18

theorem d20215 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 75 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u4x0 (d20211 v h) b25 b41 b18
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b79 : v 79 := u6x0 (d20213 v h) b86 b75 b25 b41 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b189 : v 189 := u7x0 (d20214 v h) b153 b80 b76 (neg2 b6) b77 b18
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b49 : ¬ v 49 := u7x0 (d16681 v h) b75 (neg2 b6) b76 (neg2 b57) b73 (neg2 b3)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d20216 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 75 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : v 86 := u5x0 (d20215 v h) b75 b25 b41 b18
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20211 v h) b25 b41 b18
  have b12 : ¬ v 12 := u8x0 (d17823 v h) b41 b75 b25 (neg2 b6) b76 b73 (neg2 b3)
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b80 : v 80 := u7x1 (d18386 v h) b79 b26 b25 (neg2 b74) (neg2 b3) b18
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b5 : ¬ v 5 := u13x3 (d17824 v h) (neg2 b43) (neg2 b115) b12 b41 b25 (neg2 b27) b154 (neg2 b74) (neg2 b6) b118 b79 b18
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b88 : v 88 := u7x1 (d18301 v h) b87 b5 b160 b154 (neg2 b74) b18
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d20217 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b156 : ¬ v 156 := u5x0 (d20192 v h) b26 b25 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b86 : v 86 := u5x0 (d20215 v h) b75 b25 b41 b18
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b79 : v 79 := u5x0 (d20216 v h) b75 b25 b41 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17108 v h) b115 b41 (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b87 : ¬ v 87 := u5x3 h.g17.c2153 b41 b45 (neg2 b86) b68
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20218 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u4x0 (d20201 v h) b25 b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b26 : ¬ v 26 := u4x0 (d20210 v h) b25 b41 b18
  have b78 : v 78 := u4x0 (d20190 v h) b26 b25 b18
  have b156 : ¬ v 156 := u5x0 (d20192 v h) b26 b25 b41 b18
  have b157 : ¬ v 157 := u5x0 (d20199 v h) b26 b25 b41 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b75 : v 75 := u4x0 (d20217 v h) b25 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b116 : v 116 := u7x1 (d18368 v h) b80 b26 b25 (neg2 b74) (neg2 b3) b18
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d20219 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ ¬ v 7 ∨ ¬ v 76 ∨ v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d20220 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 136 ∨ v 80 ∨ v 10 ∨ v 28 ∨ v 79 ∨ v 27 ∨ v 43 ∨ v 4 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b127 : v 127 := u10x4 (d15896 v h) b261 b277 (neg2 b7) (neg2 b2) b20 b4 b18 (neg2 b69) b6
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b199 : v 199 := u14x4 (d15894 v h) (neg2 b101) b163 b261 (neg2 b127) b43 b28 b20 b27 b18 (neg2 b3) b79 b80 (neg2 b17)
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b240 : v 240 := u5x4 h.g37.c4820 b27 (neg2 b127) b43 (neg2 b199)
  exact u6x6 (d16933 v h) (neg2 b240) b28 (neg2 b77) b286 b285 b287

theorem d20221 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 84 ∨ ¬ v 87 ∨ v 162 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 21 ∨ v 79 ∨ v 121 ∨ v 27 ∨ v 160 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b161 : v 161 := u6x3 (d17172 v h) (neg2 b77) b27 (neg2 b163) b162 b160
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b34 : ¬ v 34 := u6x1 (d19941 v h) (neg2 b42) b79 b80 (neg2 b2) b78
  have b37 : v 37 := u5x1 h.g16.c1901 b34 b70 (neg2 b83) (neg2 b84)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d20222 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 88 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 21 ∨ v 28 ∨ v 79 ∨ v 121 ∨ v 27 ∨ v 43 ∨ v 4 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b261 : ¬ v 261 := u13x0 (d20221 v h) (neg2 b84) (neg2 b87) b162 b80 (neg2 b19) (neg2 b21) b79 b121 b27 b160 b70 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b136 : v 136 := u11x1 (d20220 v h) b261 b80 b10 b28 b79 b27 b43 b4 b6 b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b5 : ¬ v 5 := u4x0 h.g0.c43 (neg2 b9) (neg2 b19) (neg2 b21)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b277 : v 277 := u10x1 (d15896 v h) b261 (neg2 b7) (neg2 b2) b127 b20 b4 b18 (neg2 b69) b6
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b122 : ¬ v 122 := u3x1 h.g46.c6564 (neg2 b277) b4
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b42 : ¬ v 42 := u4x2 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b45)
  exact u9x9 (d18417 v h) (neg2 b199) b376 b348 b320 b42 b85 b43 b122 b6

theorem d20223 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 115 ∨ v 80 ∨ ¬ v 19 ∨ v 28 ∨ v 79 ∨ v 27 ∨ v 43 ∨ v 75 ∨ v 4 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b76 : v 76 := u7x5 (d18397 v h) b75 (neg2 b25) b27 b6 b73 (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b71 : ¬ v 71 := u8x0 (d18318 v h) b4 b88 b160 b6 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u14x0 (d20222 v h) b88 b80 (neg2 b19) (neg2 b21) b28 b79 b121 b27 b43 b4 b6 b41 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : v 36 := u5x0 h.g17.c2068 b37 (neg2 b82) b79 b80
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b72 : v 72 := u7x5 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b70
  have b40 : v 40 := u5x4 h.g16.c1908 b34 b37 (neg2 b82) b71
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b15 : ¬ v 15 := u4x1 h.g1.c106 (neg2 b7) (neg2 b36) (neg2 b40)
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  exact u4x4 (d7891 v h) b75 b11 b5 b15

theorem d20224 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 5 ∨ v 66 ∨ ¬ v 46 ∨ ¬ v 88 ∨ ¬ v 21 ∨ v 157 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b22 : v 22 := u7x4 (d18400 v h) b5 b274 b163 (neg2 b158) (neg2 b74) b18
  have b45 : v 45 := u5x1 h.g17.c2145 b41 b66 (neg2 b87) (neg2 b88)
  exact u4x4 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45) (neg2 b46)

theorem d20225 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 80 ∨ ¬ v 19 ∨ v 28 ∨ v 79 ∨ v 27 ∨ v 43 ∨ v 75 ∨ v 4 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b76 : v 76 := u7x5 (d18397 v h) b75 (neg2 b25) b27 b6 b73 (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b88 : v 88 := u13x0 (d20223 v h) b115 b80 (neg2 b19) b28 b79 b27 b43 b75 b4 b6 b41 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : v 36 := u5x0 h.g17.c2068 b37 (neg2 b82) b79 b80
  have b5 : ¬ v 5 := u4x0 h.g1.c98 (neg2 b7) (neg2 b35) (neg2 b36)
  have b261 : v 261 := u10x0 (d20224 v h) b5 b66 (neg2 b46) (neg2 b88) (neg2 b21) b157 b6 b41 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b42 : v 42 := u17x0 (d18408 v h) (neg2 b77) b376 b348 b320 b85 b43 b10 (neg2 b21) b158 (neg2 b19) b4 (neg2 b25) b27 b6 (neg2 b74) b18
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  exact u4x4 (d7890 v h) b75 b11 b5 (neg2 b68)

theorem d20226 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 19 ∨ v 28 ∨ v 79 ∨ v 27 ∨ v 43 ∨ v 75 ∨ v 4 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b76 : v 76 := u7x5 (d18397 v h) b75 (neg2 b25) b27 b6 b73 (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b115 : v 115 := u12x0 (d20225 v h) b80 (neg2 b19) b28 b79 b27 b43 b75 b4 b6 b41 b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b42 : v 42 := u17x0 (d18408 v h) (neg2 b77) b376 b348 b320 b85 b43 b10 (neg2 b21) b158 (neg2 b19) b4 (neg2 b25) b27 b6 (neg2 b74) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b34 : ¬ v 34 := u6x1 (d19941 v h) (neg2 b42) b79 b80 (neg2 b2) b78
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : v 35 := u12x1 (d17747 v h) b34 b190 b226 (neg2 b83) b193 b157 b229 b6 (neg2 b74) b154 b18
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  exact u8x8 (d17749 v h) (neg2 b162) b34 (neg2 b35) b71 (neg2 b76) b6 b70 b18

theorem d20227 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 235 ∨ v 285 ∨ v 277 ∨ v 10 ∨ v 20 ∨ v 28 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 27 ∨ v 43 ∨ v 4 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b127 : v 127 := u10x4 (d15896 v h) b261 b277 (neg2 b7) (neg2 b2) b20 b4 b18 (neg2 b69) b6
  have b199 : v 199 := u7x4 (d15893 v h) b235 (neg2 b7) (neg2 b2) b163 b20 b18
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b240 : v 240 := u5x4 h.g37.c4820 b27 (neg2 b127) b43 (neg2 b199)
  exact u6x6 (d16933 v h) (neg2 b240) b28 (neg2 b77) b286 b285 b287

theorem d20228 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 285 ∨ v 277 ∨ v 369 ∨ ¬ v 30 ∨ ¬ v 80 ∨ v 10 ∨ v 131 ∨ v 20 ∨ ¬ v 7 ∨ ¬ v 77 ∨ v 121 ∨ v 27 ∨ v 43 ∨ ¬ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b261 : v 261 := u14x0 (d20227 v h) b235 b285 b277 b10 b20 b28 (neg2 b7) (neg2 b77) b27 b43 b4 b6 b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b199 : v 199 := u8x3 (d15812 v h) (neg2 b30) (neg2 b42) b235 (neg2 b26) b127 (neg2 b25) (neg2 b17)
  have b132 : v 132 := u8x3 (d19193 v h) (neg2 b199) b27 b370 b43 b28 (neg2 b80) b369
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  exact u6x6 (d17123 v h) (neg2 b77) b28 b131 b130 b129 (neg2 b132)

theorem d20229 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 27 ∨ v 43 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b76 : v 76 := u7x5 (d18397 v h) b75 (neg2 b25) b27 b6 b73 (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b19 : v 19 := u9x0 (d20219 v h) b20 (neg2 b7) (neg2 b76) b43 (neg2 b26) b6 b41 b18
  have b80 : v 80 := u11x0 (d20226 v h) (neg2 b19) b28 b79 b27 b43 b75 b4 b6 b41 b18
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b5 : v 5 := u4x2 (d7891 v h) b75 b11 b15
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b87 : ¬ v 87 := u18x0 (d20228 v h) b285 b277 b369 (neg2 b30) (neg2 b80) b10 b131 b20 (neg2 b7) (neg2 b77) b121 b27 b43 (neg2 b26) b6 (neg2 b25) b18
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b46 : v 46 := u5x2 h.g18.c2268 b43 b73 b75 (neg2 b88)
  have b42 : v 42 := u17x0 (d18408 v h) (neg2 b77) b376 b348 b320 b85 b43 b10 (neg2 b21) b158 (neg2 b19) b4 (neg2 b25) b27 b6 (neg2 b74) b18
  exact u4x4 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42) (neg2 b46)

theorem d20230 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 125 ∨ ¬ v 76 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b235 : v 235 := u11x1 (d15836 v h) b19 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  exact u5x5 (d17274 v h) b6 (neg2 b69) (neg2 b235) b233 b234

theorem d20231 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 239 ∨ v 203 ∨ v 20 ∨ ¬ v 21 ∨ v 167 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ v 27 ∨ v 43 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b57 : ¬ v 57 := u7x1 (d19307 v h) (neg2 b8) b80 b78 (neg2 b17) (neg2 b3) b77
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b35 : v 35 := u5x1 h.g38.c4844 b27 b43 b204 b240
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d20232 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 77 ∨ v 131 ∨ v 239 ∨ v 203 ∨ v 237 ∨ v 129 ∨ v 201 ∨ ¬ v 79 ∨ v 27 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g37.c4790 b27 b132 b43 b204 b240

theorem d20233 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 21 ∨ v 180 ∨ v 167 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ v 43 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b77 : v 77 := u13x0 (d20231 v h) b239 b203 b20 (neg2 b21) b167 b80 (neg2 b19) (neg2 b79) b27 b43 b41 b18
  have b28 : v 28 := u11x0 (d20232 v h) (neg2 b77) b131 b239 b203 b237 b129 b201 (neg2 b79) b27 b43
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b25) (neg2 b28)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d20234 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  exact u4x4 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57) (neg2 b58)

theorem d20236 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 76 ∨ v 4 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d20237 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ v 43 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b180 : v 180 := u12x2 (d20233 v h) b20 (neg2 b21) b167 b80 (neg2 b19) (neg2 b79) (neg2 b76) b27 b43 b41 b18
  have b77 : v 77 := u13x0 (d20231 v h) b239 b203 b20 (neg2 b21) b167 b80 (neg2 b19) (neg2 b79) b27 b43 b41 b18
  have b179 : v 179 := u4x3 (d17200 v h) b85 (neg2 b180) b178
  have b28 : v 28 := u11x0 (d20232 v h) (neg2 b77) b131 b239 b203 b237 b129 b201 (neg2 b79) b27 b43
  have b23 : v 23 := u3x2 h.g27.c3626 (neg2 b179) (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b25) (neg2 b28)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  exact u5x5 h.g11.c1225 b8 (neg2 b69) b78 b14 b80

theorem d20238 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d20239 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b20 : v 20 := u10x0 (d20237 v h) b80 (neg2 b21) (neg2 b19) (neg2 b79) (neg2 b76) b27 b43 b41 b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b77 : ¬ v 77 := u9x7 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 b142
  have b89 : v 89 := u4x0 (d17256 v h) (neg2 b216) b214 b215
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d20240 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 43 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b76 : v 76 := u7x5 (d18397 v h) b75 (neg2 b25) b27 b6 b73 (neg2 b3)
  have b79 : v 79 := u8x0 (d20229 v h) b27 b43 b75 (neg2 b26) b6 b41 b18
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b19 : v 19 := u8x0 (d20230 v h) b161 b233 b197 b125 (neg2 b76) b6 b18
  have b80 : v 80 := u9x0 (d20239 v h) (neg2 b19) (neg2 b79) (neg2 b76) b27 b43 (neg2 b26) b41 b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b220 : v 220 := u4x2 h.g44.c6072 b148 b184 b256
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b15 : v 15 := u6x1 (d18435 v h) (neg2 b79) b218 b184 b254 b32
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b40 : v 40 := u5x1 h.g44.c6292 b24 b163 (neg2 b220) b235
  have b371 : v 371 := u5x1 (d17076 v h) b256 b369 (neg2 b80) b370
  have b34 : ¬ v 34 := u4x2 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b40)
  have b199 : ¬ v 199 := u3x1 h.g54.c7343 (neg2 b371) b27
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d20241 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 111 ∨ ¬ v 76 ∨ v 19 ∨ v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b7 : ¬ v 7 := u9x2 (d20219 v h) b19 b20 (neg2 b76) b43 (neg2 b26) b6 b41 b18
  exact u4x4 (d17369 v h) b7 b110 b111 b112

theorem d20242 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 230 ∨ v 194 ∨ v 158 ∨ ¬ v 21 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d20243 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 27 ∨ v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b156 : ¬ v 156 := u13x0 (d20157 v h) b126 b198 b234 b162 b19 b118 b43 (neg2 b26) (neg2 b27) b121 b6 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b161 : v 161 := u7x1 (d20000 v h) (neg2 b76) b156 b86 b19 b85 b18
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b20 : ¬ v 20 := u6x0 (d20242 v h) b230 b194 b158 (neg2 b21) b18
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b7 : ¬ v 7 := u9x2 (d20219 v h) b19 b20 (neg2 b76) b43 (neg2 b26) b6 b41 b18
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b168 : ¬ v 168 := u5x2 h.g39.c5025 b20 b127 b199 b235
  have b111 : v 111 := u9x1 (d20241 v h) b20 (neg2 b76) b19 b43 (neg2 b26) b6 b41 b18
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u5x5 (d17233 v h) b7 b203 b201 (neg2 b204) b202

theorem d20244 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b27 : v 27 := u7x0 (d20240 v h) b43 b75 (neg2 b26) b6 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b76 : ¬ v 76 := u7x0 (d20243 v h) (neg2 b27) b43 (neg2 b26) b6 b41 b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b189 : v 189 := u9x6 (d18342 v h) b75 (neg2 b26) (neg2 b27) b6 (neg2 b101) b76 (neg2 b3) b18
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b163 : v 163 := u12x0 (d18243 v h) b42 b43 (neg2 b11) b127 b376 b348 b320 b85 b22 (neg2 b2) b18
  have b235 : v 235 := u5x4 h.g35.c4471 b18 b127 b42 b50
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  exact u4x4 (d16911 v h) b274 b275 b5 (neg2 b235)

theorem d20245 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 156 ∨ v 163 ∨ v 126 ∨ v 198 ∨ v 124 ∨ v 196 ∨ v 111 ∨ v 27 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b199 : v 199 := u7x4 (d15893 v h) b235 (neg2 b7) (neg2 b2) b163 b20 b18
  have b197 : v 197 := u6x5 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b36 : v 36 := u5x1 h.g39.c5076 b20 b163 b52 b235
  have b127 : v 127 := u5x1 h.g39.c5022 b20 b163 b52 b235
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b125 : v 125 := u6x4 (d17116 v h) (neg2 b77) b27 (neg2 b127) b124 b126
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  exact u2x2 h.g23.c3275 (neg2 b125) b83

theorem d20246 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 126 ∨ v 198 ∨ v 234 ∨ v 124 ∨ v 196 ∨ v 131 ∨ v 167 ∨ v 203 ∨ v 28 ∨ v 111 ∨ v 27 ∨ v 157 ∨ v 81 ∨ v 6 ∨ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b235 : v 235 := u10x0 (d20245 v h) (neg2 b156) b163 b126 b198 b124 b196 b111 b27 b18
  have b233 : v 233 := u5x3 (d17274 v h) b6 (neg2 b69) (neg2 b235) b234
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b166 : ¬ v 166 := u3x0 h.g26.c3547 (neg2 b95) b60
  have b202 : ¬ v 202 := u3x0 h.g29.c3779 (neg2 b95) b60
  have b130 : ¬ v 130 := u3x0 h.g24.c3315 (neg2 b95) b60
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g37.c4773 b27 b132 b168 b204 (neg2 b235)

theorem d20248 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 28 ∨ v 111 ∨ v 27 ∨ ¬ v 76 ∨ v 81 ∨ v 93 ∨ v 6 ∨ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b163 : v 163 := u17x0 (d20246 v h) b126 b198 b234 b124 b196 b131 b167 b203 b28 b111 b27 b157 b81 b6 b85 b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g37.c4781 b27 b132 (neg2 b163) b204 b240

theorem d20249 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 19 ∨ ¬ v 7 ∨ v 79 ∨ v 78 ∨ ¬ v 21 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b37 : ¬ v 37 := u4x3 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d20250 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 27 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b43 : v 43 := u6x0 (d20244 v h) b75 (neg2 b26) b6 b41 b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b19 : v 19 := u10x0 (d20248 v h) b28 b111 b27 (neg2 b76) b81 b93 b6 b85 b18
  have b80 : v 80 := u7x0 (d20249 v h) (neg2 b19) (neg2 b7) b79 b78 (neg2 b21) (neg2 b43)
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  have b16 : v 16 := u5x4 h.g11.c1158 b6 (neg2 b69) b12 b75
  have b5 : ¬ v 5 := u7x2 (d16314 v h) (neg2 b43) (neg2 b19) b72 b18 b70 b71
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  exact u4x4 (d7891 v h) b75 b11 b5 b15

theorem d20251 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 131 ∨ v 239 ∨ v 203 ∨ v 20 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 43 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b8 : v 8 := u9x4 (d15072 v h) (neg2 b74) b20 b80 b77 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g43.c6009 b31 b132 b47 b204 b240

theorem d20252 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 77 ∨ v 131 ∨ v 239 ∨ v 203 ∨ v 237 ∨ v 129 ∨ v 201 ∨ v 45 ∨ ¬ v 79 ∨ v 29 ∨ v 81 ∨ v 93 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d20253 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 43 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b77 : v 77 := u13x0 (d20251 v h) b131 b239 b203 b20 b80 (neg2 b19) (neg2 b79) b27 (neg2 b43) (neg2 b26) (neg2 b25) b18
  have b28 : v 28 := u13x0 (d20252 v h) (neg2 b77) b131 b239 b203 b237 b129 b201 b45 (neg2 b79) b29 b81 b93
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b25) (neg2 b28)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17203 v h) (neg2 b77) b31 b178 b179
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d20254 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 19 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b20 : v 20 := u10x0 (d20253 v h) b80 (neg2 b19) (neg2 b79) b27 (neg2 b76) (neg2 b43) (neg2 b26) (neg2 b25) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b77 : ¬ v 77 := u9x7 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 b142
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b89 : v 89 := u4x0 (d17256 v h) (neg2 b216) b214 b215
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d20255 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 19 ∨ ¬ v 43 ∨ v 71 ∨ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u7x2 (d15815 v h) b71 (neg2 b19) (neg2 b43) b18 b72 b70
  have b5 : ¬ v 5 := u7x2 (d16314 v h) (neg2 b43) (neg2 b19) b72 b18 b70 b71
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x0 h.g7.c624 (neg2 b35) (neg2 b42) (neg2 b43)
  exact u7x7 (d15821 v h) b71 b34 (neg2 b35) (neg2 b19) b18 b72 b70

theorem d20256 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b43 : v 43 := u6x0 (d20244 v h) b75 (neg2 b26) b6 b41 b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b79 : v 79 := u8x0 (d20250 v h) b27 (neg2 b76) b75 (neg2 b26) b6 b41 b18
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b19 : v 19 := u8x0 (d20230 v h) b161 b233 b197 b125 (neg2 b76) b6 b18
  have b80 : v 80 := u9x0 (d20254 v h) (neg2 b19) (neg2 b79) b27 (neg2 b76) (neg2 b43) (neg2 b26) b41 b18
  have b30 : v 30 := u5x2 h.g14.c1699 b27 b73 b75 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b72 : ¬ v 72 := u5x4 h.g10.c1130 b6 b73 b12 b75
  exact u6x6 (d20255 v h) b72 (neg2 b19) (neg2 b43) b71 b70 b18

theorem d20257 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u6x0 (d20244 v h) b75 (neg2 b26) b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b27 : v 27 := u7x0 (d20256 v h) (neg2 b76) b75 (neg2 b26) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b22 : v 22 := u10x2 (d20169 v h) b4 b10 b122 b192 b228 b5 (neg2 b76) b6 b18
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d20258 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b43 : v 43 := u6x0 (d20244 v h) b75 (neg2 b26) b6 b41 b18
  have b76 : ¬ v 76 := u6x0 (d20257 v h) b75 (neg2 b26) b6 b41 b18
  have b27 : v 27 := u7x2 (d18397 v h) b75 (neg2 b25) b6 b73 b76 (neg2 b3)
  exact u6x6 (d20180 v h) b75 (neg2 b43) (neg2 b27) (neg2 b26) b76 b18

theorem d20259 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 75 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d20260 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b75 : v 75 := u5x0 (d20258 v h) (neg2 b26) b6 b41 b18
  have b76 : ¬ v 76 := u3x0 (d20259 v h) (neg2 b75) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b22 : ¬ v 22 := u8x0 (d18399 v h) (neg2 b25) b27 b6 b73 b76 (neg2 b17) (neg2 b3)
  have b88 : ¬ v 88 := u10x0 (d18407 v h) (neg2 b26) (neg2 b25) b27 b6 (neg2 b74) b81 b76 (neg2 b3) b18
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b19 : v 19 := u7x2 (d18339 v h) b88 (neg2 b75) b6 b154 (neg2 b74) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b43 : v 43 := u21x0 (d18409 v h) b10 (neg2 b21) b72 (neg2 b84) b158 (neg2 b19) b88 b4 (neg2 b26) b210 b246 b174 (neg2 b25) b27 b6 b154 (neg2 b74) b76 (neg2 b17) b18
  have b45 : ¬ v 45 := u4x3 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43)
  have b71 : v 71 := u6x3 (d20255 v h) b72 (neg2 b19) (neg2 b43) b70 b18
  have b42 : v 42 := u20x0 (d18410 v h) b45 (neg2 b43) b176 b72 (neg2 b19) (neg2 b26) (neg2 b25) b78 b27 b70 b6 b112 b73 (neg2 b69) (neg2 b2) b81 b76 (neg2 b3) b18
  have b160 : v 160 := u8x3 (d18318 v h) (neg2 b71) b4 b88 b6 b154 (neg2 b74) b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b244 : ¬ v 244 := u5x0 (d16997 v h) b45 (neg2 b86) b320 b321
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d20261 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u5x0 (d20258 v h) (neg2 b26) b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b27 : v 27 := u5x0 (d20260 v h) (neg2 b26) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b76 : ¬ v 76 := u3x0 (d20259 v h) (neg2 b75) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b121 : v 121 := u6x3 (d16883 v h) (neg2 b74) b18 (neg2 b122) b120 b118
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b24 : v 24 := u5x0 h.g44.c6253 b127 b48 b199 b235
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b230 : ¬ v 230 := u6x3 (d16905 v h) (neg2 b74) b18 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d20262 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b75 : v 75 := u5x0 (d20258 v h) (neg2 b26) b6 b41 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b76 : ¬ v 76 := u3x0 (d20259 v h) (neg2 b75) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b27 : v 27 := u5x0 (d20260 v h) (neg2 b26) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b43 : v 43 := u5x0 (d20261 v h) (neg2 b26) b6 b41 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b22 : v 22 := u10x4 (d18353 v h) b196 b19 b18 b261 (neg2 b75) b5 b6 (neg2 b74) (neg2 b3)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c443 (neg2 b21) (neg2 b22) (neg2 b45)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d20263 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 87 ∨ ¬ v 76 ∨ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b161 : v 161 := u8x1 (d20230 v h) b19 b233 b197 b125 (neg2 b76) b6 b18
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b12 : v 12 := u5x2 h.g11.c1211 b8 b77 b79 (neg2 b72)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b80 : ¬ v 80 := u5x4 h.g14.c1654 b26 b29 b70 b71
  have b57 : ¬ v 57 := u8x0 (d18223 v h) (neg2 b12) b80 (neg2 b20) b77 b79 (neg2 b17) (neg2 b3)
  have b120 : v 120 := u6x4 (d16883 v h) (neg2 b74) b18 (neg2 b122) b121 b118
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b40 : ¬ v 40 := u4x3 h.g6.c522 (neg2 b27) (neg2 b32) (neg2 b35)
  have b183 : ¬ v 183 := u3x0 h.g27.c3653 (neg2 b83) b40
  have b219 : ¬ v 219 := u3x0 h.g30.c3885 (neg2 b83) b40
  have b255 : ¬ v 255 := u3x0 h.g33.c4117 (neg2 b83) b40
  have b256 : v 256 := u8x2 (d17392 v h) (neg2 b69) b148 b182 b218 b219 b183 b16
  exact u4x4 (d17312 v h) b93 (neg2 b256) b254 b255

theorem d20264 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 19 ∨ ¬ v 76 ∨ v 6 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  exact u8x8 (d20230 v h) b19 b161 b233 b197 b125 (neg2 b76) b6 b18

theorem d20265 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : ¬ v 79 := u8x6 (d17661 v h) b26 b157 b121 b118 (neg2 b74) b154 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b43 : v 43 := u7x0 (d20263 v h) (neg2 b87) (neg2 b76) b26 b6 (neg2 b25) b18
  have b71 : ¬ v 71 := u5x0 (d20264 v h) b19 (neg2 b76) b6 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b12 : v 12 := u5x2 h.g11.c1211 b8 b77 b79 (neg2 b72)
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b80 : ¬ v 80 := u5x4 h.g14.c1654 b26 b29 b70 b71
  have b57 : ¬ v 57 := u8x0 (d18223 v h) (neg2 b12) b80 (neg2 b20) b77 b79 (neg2 b17) (neg2 b3)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4118 (neg2 b87) b48
  have b219 : ¬ v 219 := u3x0 h.g30.c3886 (neg2 b87) b48
  have b147 : ¬ v 147 := u3x0 h.g25.c3421 (neg2 b87) b48
  have b148 : ¬ v 148 := u5x2 (d17156 v h) b16 (neg2 b69) b147 b146
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  have b220 : ¬ v 220 := u5x2 (d17269 v h) b16 (neg2 b69) b218 b219
  have b184 : v 184 := u4x1 h.g44.c6072 b148 b220 b256
  have b266 : ¬ v 266 := u3x0 h.g45.c6478 (neg2 b184) b24
  have b261 : v 261 := u3x2 (d12731 v h) (neg2 b184) b16
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20266 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 76 ∨ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b75 : v 75 := u7x0 (d18397 v h) (neg2 b25) b27 b6 b73 b76 (neg2 b3)
  have b22 : ¬ v 22 := u8x0 (d18399 v h) (neg2 b25) b27 b6 b73 b76 (neg2 b17) (neg2 b3)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b72 : v 72 := u9x0 (d18288 v h) b26 (neg2 b75) (neg2 b79) (neg2 b25) b70 (neg2 b74) (neg2 b17) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  exact u8x8 (d18136 v h) (neg2 b72) b176 b210 b246 b138 b12 (neg2 b69) b81

theorem d20267 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b5 : v 5 := u20x1 (d18294 v h) b43 (neg2 b78) b26 b376 b348 b320 b85 b22 b75 b160 (neg2 b25) b70 b6 b73 (neg2 b2) b118 b76 (neg2 b17) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b88 : ¬ v 88 := u18x0 (d18317 v h) b43 (neg2 b5) b8 b26 b22 b57 b75 b79 (neg2 b25) (neg2 b27) b6 b154 (neg2 b74) b33 b76 (neg2 b17) b18
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x1 (d17044 v h) b43 (neg2 b87) b348 b349
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b42 : v 42 := u20x0 (d18321 v h) b197 b233 b125 b88 (neg2 b5) b8 b26 b75 b79 b124 b196 b160 (neg2 b25) b6 b154 (neg2 b74) b76 (neg2 b17) b18
  have b95 : ¬ v 95 := u4x1 (d17337 v h) b57 b356 b355
  have b4 : ¬ v 4 := u7x3 (d10785 v h) (neg2 b42) (neg2 b12) b75 b73 (neg2 b2) b76
  have b71 : ¬ v 71 := u8x0 (d18318 v h) b4 b88 b160 b6 b154 (neg2 b74) b18
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b176 : ¬ v 176 := u5x2 h.g42.c5594 b22 b127 b199 b235
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b94 : ¬ v 94 := u4x1 (d17329 v h) b57 b327 b328
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b188 : ¬ v 188 := u3x0 h.g28.c3688 (neg2 b96) b57
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d20268 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 184 ∨ v 147 ∨ v 255 ∨ v 219 ∨ v 32 ∨ v 16 ∨ v 93 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3412 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b220 : ¬ v 220 := u5x2 (d17269 v h) b16 (neg2 b69) b218 b219
  have b148 : ¬ v 148 := u5x2 (d17156 v h) b16 (neg2 b69) b147 b146
  have b256 : ¬ v 256 := u4x1 (d17312 v h) b93 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d20269 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 21 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u6x0 (d20267 v h) b75 b43 b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b4 : v 4 := u8x1 (d18254 v h) (neg2 b72) b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b80 : ¬ v 80 := u4x2 (d7686 v h) b30 (neg2 b79) b11
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b78 : ¬ v 78 := u9x0 (d20268 v h) b184 b147 b255 b219 b32 b16 b93 (neg2 b69)
  have b35 : ¬ v 35 := u15x1 (d18278 v h) b43 (neg2 b5) b78 b75 b80 (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b38 : ¬ v 38 := u17x1 (d18281 v h) b43 b26 b78 b226 b85 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d20270 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 71 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b44 : ¬ v 44 := u4x2 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b46)
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d20271 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 71 ∨ v 21 ∨ ¬ v 79 ∨ v 153 ∨ v 75 ∨ v 43 ∨ v 124 ∨ v 196 ∨ v 160 ∨ ¬ v 27 ∨ v 377 ∨ v 76 ∨ v 26 ∨ v 6 ∨ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b72 : ¬ v 72 := u8x0 (d18254 v h) b4 b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b88 : v 88 := u8x2 (d18318 v h) (neg2 b71) b4 b160 b6 b154 (neg2 b74) b18
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b53 : v 53 := u4x0 (d19513 v h) b37 b153 b9
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b51 : ¬ v 51 := u4x2 h.g6.c575 (neg2 b27) (neg2 b29) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d20272 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 21 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : v 71 := u7x0 (d20269 v h) b21 b75 b43 b6 b41 b18
  have b79 : v 79 := u6x0 (d20267 v h) b75 b43 b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : v 5 := u20x1 (d18294 v h) b43 (neg2 b78) b26 b376 b348 b320 b85 b22 b75 b160 (neg2 b25) b70 b6 b73 (neg2 b2) b118 b76 (neg2 b17) b18
  have b35 : v 35 := u17x2 (d18263 v h) b43 b26 (neg2 b78) b226 b41 b75 (neg2 b79) b19 (neg2 b25) b6 b154 (neg2 b74) b118 b76 (neg2 b17) b18
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b4 : v 4 := u20x0 (d20271 v h) (neg2 b35) (neg2 b5) (neg2 b78) (neg2 b71) b21 (neg2 b79) b153 b75 b43 b124 b196 b160 (neg2 b27) b377 b76 b26 b6 b376 b18
  have b42 : ¬ v 42 := u7x0 (d10785 v h) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b88 : ¬ v 88 := u23x2 (d18312 v h) b42 b34 b43 (neg2 b5) (neg2 b78) b26 b226 b376 b348 b320 b85 b22 b75 b19 (neg2 b25) b6 b154 (neg2 b74) b118 b76 (neg2 b17) b18
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u5x5 (d17044 v h) b43 (neg2 b235) (neg2 b87) b348 b349

theorem d20273 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b71 : v 71 := u7x0 (d20269 v h) b21 b75 b43 b6 b41 b18
  have b20 : v 20 := u7x0 (d20270 v h) (neg2 b71) b75 b43 b6 b41 b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b110 : v 110 := u5x3 (d12033 v h) b8 (neg2 b69) b112 (neg2 b71)
  have b78 : ¬ v 78 := u7x0 (d20272 v h) b21 b75 b43 b6 b41 b18
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d20274 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b79 : v 79 := u6x0 (d20267 v h) b75 b43 b6 b41 b18
  have b21 : v 21 := u6x0 (d20273 v h) b75 b43 b6 b41 b18
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b72 : v 72 := u5x4 h.g14.c1656 b26 b29 b70 (neg2 b79)
  have b80 : ¬ v 80 := u5x4 h.g14.c1657 b26 b29 b70 (neg2 b79)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b4 : v 4 := u8x1 (d18254 v h) (neg2 b72) b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b78 : ¬ v 78 := u5x1 (d17295 v h) b29 (neg2 b244) b243 b242
  have b35 : ¬ v 35 := u15x1 (d18278 v h) b43 (neg2 b5) b78 b75 b80 (neg2 b79) (neg2 b25) (neg2 b27) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  have b38 : ¬ v 38 := u17x1 (d18281 v h) b43 b26 b78 b226 b85 b75 b80 (neg2 b79) b19 (neg2 b25) b6 (neg2 b74) b118 b76 (neg2 b3) b18
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d20275 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b75 : v 75 := u5x0 (d20274 v h) b43 b6 b41 b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b79 : ¬ v 79 := u9x3 (d18288 v h) b72 b26 (neg2 b75) (neg2 b25) b70 (neg2 b74) (neg2 b17) b18
  have b71 : v 71 := u7x0 (d15923 v h) b72 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17115 v h) b6 (neg2 b69) b124 b125 b126
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b5 : ¬ v 5 := u15x1 (d18338 v h) (neg2 b88) b43 b8 b22 (neg2 b12) (neg2 b71) b26 (neg2 b75) b79 b19 b6 (neg2 b74) b118 b18
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d20276 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 32 ∨ v 203 ∨ v 131 ∨ ¬ v 24 ∨ v 71 ∨ v 129 ∨ v 201 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 110 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 321 ∨ v 349 ∨ v 377 ∨ v 293 ∨ v 81 ∨ v 26 ∨ v 70 ∨ v 41 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u8x2 (d18323 v h) b71 b32 b42 (neg2 b43) b26 (neg2 b27) b70
  have b48 : v 48 := u5x4 h.g17.c2224 b42 b45 b70 b71
  have b44 : ¬ v 44 := u4x2 h.g5.c442 (neg2 b20) (neg2 b24) (neg2 b48)
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20277 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 21 ∨ ¬ v 110 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b24 : v 24 := u5x4 h.g12.c1411 b18 b21 b70 b71
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b42 : v 42 := u22x0 (d20276 v h) b32 b203 b131 (neg2 b24) b71 b129 b201 b8 (neg2 b20) (neg2 b110) (neg2 b43) (neg2 b27) b321 b349 b377 b293 b81 b26 b70 b41 (neg2 b69)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b163 : v 163 := u5x2 h.g35.c4455 b18 b127 b50 b58
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u5x5 (d17045 v h) (neg2 b244) b45 (neg2 b87) b348 b349

theorem d20278 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 71 ∨ v 21 ∨ v 79 ∨ v 75 ∨ ¬ v 43 ∨ v 76 ∨ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b72 : ¬ v 72 := u8x1 (d18324 v h) (neg2 b71) b42 b124 b196 b6 (neg2 b69) b18
  have b88 : v 88 := u20x4 (d18321 v h) b42 b197 b233 b125 (neg2 b5) b8 b26 b75 b79 b124 b196 b160 (neg2 b25) b6 b154 (neg2 b74) b76 (neg2 b17) b18
  have b23 : v 23 := u5x3 h.g12.c1424 b18 b21 (neg2 b74) b72
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b4 : v 4 := u19x5 (d18295 v h) b72 b229 b193 b121 (neg2 b43) (neg2 b20) (neg2 b78) b26 b226 b30 b22 (neg2 b25) (neg2 b27) b70 (neg2 b74) b118 (neg2 b3) b18
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b80 : ¬ v 80 := u8x2 (d17974 v h) b31 b14 b93 (neg2 b78) b178 (neg2 b69) b81
  have b58 : ¬ v 58 := u7x0 (d15918 v h) (neg2 b4) (neg2 b12) b77 (neg2 b2) b79 b80
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b122 : ¬ v 122 := u5x1 h.g36.c4581 b26 b42 b50 b58
  have b158 : ¬ v 158 := u6x5 (d9168 v h) b58 b356 b328 b384 b57
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  exact u2x2 (d12718 v h) b261 b158

theorem d20279 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 79 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b71 : v 71 := u7x0 (d20277 v h) b21 (neg2 b110) b75 b6 b41 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b5 : ¬ v 5 := u11x0 (d20278 v h) (neg2 b71) b21 b79 b75 (neg2 b43) b76 b26 b6 (neg2 b25) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b88 : v 88 := u8x2 (d18318 v h) (neg2 b71) b4 b160 b6 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : ¬ v 35 := u19x3 (d18298 v h) (neg2 b88) (neg2 b43) b4 (neg2 b11) b5 b26 b226 b30 b22 b41 b79 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b199 : ¬ v 199 := u4x3 (d19529 v h) b35 b5 b153
  have b51 : v 51 := u4x1 (d19528 v h) b35 b5 b153
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b68 : v 68 := u11x2 (d18190 v h) b66 (neg2 b43) (neg2 b115) b49 b41 (neg2 b38) b75 b73 b33 b76
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20280 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 193 ∨ v 121 ∨ v 190 ∨ v 44 ∨ v 42 ∨ v 8 ∨ v 349 ∨ v 348 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b230 : ¬ v 230 := u5x1 (d17047 v h) b42 (neg2 b87) b348 b349
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d20281 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 86 ∨ v 15 ∨ v 171 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 189 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b172 : ¬ v 172 := u5x3 (d17191 v h) b29 (neg2 b78) b171 b170
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d20282 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 171 ∨ v 203 ∨ v 131 ∨ v 71 ∨ v 29 ∨ ¬ v 21 ∨ v 129 ∨ v 201 ∨ v 8 ∨ ¬ v 20 ∨ ¬ v 110 ∨ ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 189 ∨ v 81 ∨ v 26 ∨ v 70 ∨ v 41 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b45 : v 45 := u5x1 h.g17.c2224 b42 b70 b71 b48
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b87 : v 87 := u8x0 (d20281 v h) b86 b15 b171 b29 (neg2 b78) (neg2 b189) b41
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b204 : ¬ v 204 := u6x4 (d17237 v h) b8 (neg2 b69) b203 b201 b202
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  exact u5x5 h.g36.c4546 b26 b132 b42 b204 b240

theorem d20283 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 71 ∨ v 79 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b21 : v 21 := u6x0 (d20279 v h) b79 b75 b6 b41 b18
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b5 : ¬ v 5 := u20x0 (d20282 v h) b171 b203 b131 b71 b29 (neg2 b21) b129 b201 b8 (neg2 b20) (neg2 b110) (neg2 b43) (neg2 b27) (neg2 b189) b81 b26 b70 b41 (neg2 b101)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b80 : ¬ v 80 := u5x4 h.g14.c1654 b26 b29 b70 b71
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b163 : v 163 := u5x2 h.g35.c4455 b18 b127 b50 b58
  have b45 : ¬ v 45 := u4x3 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44)
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : ¬ v 87 := u5x3 h.g17.c2146 b41 b45 b66 b48
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d20284 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 79 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b21 : v 21 := u6x0 (d20279 v h) b79 b75 b6 b41 b18
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b32 : v 32 := u5x4 h.g14.c1655 b26 b29 b70 b71
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b171 : ¬ v 171 := u3x0 h.g27.c3575 (neg2 b72) b10
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b5 : ¬ v 5 := u20x0 (d20282 v h) b171 b203 b131 b71 b29 (neg2 b21) b129 b201 b8 (neg2 b20) (neg2 b110) (neg2 b43) (neg2 b27) (neg2 b189) b81 b26 b70 b41 (neg2 b101)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b42 : ¬ v 42 := u7x0 (d20283 v h) b71 b79 b75 b6 b41 b18
  have b45 : v 45 := u5x1 h.g17.c2224 b42 b70 b71 b48
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b87 : ¬ v 87 := u10x0 (d20280 v h) b193 b121 b190 b44 b42 b8 b349 b348 b18
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b35 : ¬ v 35 := u19x3 (d18298 v h) (neg2 b88) (neg2 b43) b4 (neg2 b11) b5 b26 b226 b30 b22 b41 b79 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 (neg2 b3) b18
  have b199 : v 199 := u5x3 h.g44.c6236 b24 b127 b163 (neg2 b256)
  exact u4x4 (d19529 v h) b35 b5 b153 (neg2 b199)

theorem d20285 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 71 ∨ v 79 ∨ v 75 ∨ ¬ v 43 ∨ v 76 ∨ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b238 : ¬ v 238 := u3x0 h.g31.c4006 (neg2 b71) b8
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b88 : v 88 := u20x4 (d18321 v h) b42 b197 b233 b125 (neg2 b5) b8 b26 b75 b79 b124 b196 b160 (neg2 b25) b6 b154 (neg2 b74) b76 (neg2 b17) b18
  have b72 : ¬ v 72 := u8x1 (d18324 v h) (neg2 b71) b42 b124 b196 b6 (neg2 b69) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b4 : v 4 := u19x5 (d18295 v h) b72 b229 b193 b121 (neg2 b43) (neg2 b20) (neg2 b78) b26 b226 b30 b22 (neg2 b25) (neg2 b27) b70 (neg2 b74) b118 (neg2 b3) b18
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b34 : v 34 := u11x0 (d18320 v h) b50 (neg2 b4) b238 b42 b8 b28 b26 (neg2 b12) b79 (neg2 b101)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d20286 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b57 : ¬ v 57 := u8x0 (d18227 v h) b75 (neg2 b25) (neg2 b27) b6 b73 b76 (neg2 b3)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b71 : v 71 := u6x0 (d20284 v h) b79 b75 b6 b41 b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b5 : ¬ v 5 := u10x0 (d20285 v h) (neg2 b71) b79 b75 (neg2 b43) b76 b26 b6 (neg2 b25) b18
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b88 : v 88 := u8x2 (d18318 v h) (neg2 b71) b4 b160 b6 b154 (neg2 b74) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : ¬ v 35 := u19x3 (d18298 v h) (neg2 b88) (neg2 b43) b4 (neg2 b11) b5 b26 b226 b30 b22 b41 b79 (neg2 b25) (neg2 b27) b6 (neg2 b74) b33 (neg2 b3) b18
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b51 : v 51 := u4x1 (d19528 v h) b35 b5 b153
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b68 : v 68 := u11x2 (d18190 v h) b66 (neg2 b43) (neg2 b115) b49 b41 (neg2 b38) b75 b73 b33 b76
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  exact u12x12 (d11734 v h) (neg2 b69) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6

theorem d20287 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 50 ∨ v 42 ∨ v 71 ∨ ¬ v 79 ∨ ¬ v 43 ∨ ¬ v 27 ∨ v 26 ∨ v 6 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b88 : ¬ v 88 := u8x2 (d18323 v h) b71 b32 b42 (neg2 b43) b26 (neg2 b27) b70
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x1 (d19857 v h) (neg2 b261) b18
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  have b230 : ¬ v 230 := u5x4 h.g35.c4499 b18 (neg2 b122) b42 b50
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : ¬ v 35 := u8x6 (d17983 v h) (neg2 b29) b194 b230 b45 (neg2 b25) (neg2 b27) (neg2 b3)
  exact u5x5 h.g37.c4754 b6 b35 (neg2 b163) b194 b230

theorem d20288 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 20 ∨ v 50 ∨ v 309 ∨ v 42 ∨ v 174 ∨ v 210 ∨ ¬ v 79 ∨ v 26 ∨ v 85 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b121 : v 121 := u8x2 (d17661 v h) b26 b157 b118 (neg2 b74) b154 (neg2 b79) b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b92 : ¬ v 92 := u3x1 h.g23.c3256 (neg2 b121) b50
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b240 : v 240 := u5x4 h.g36.c4579 b26 (neg2 b122) b42 b50
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  exact u6x6 (d16974 v h) (neg2 b240) b20 b310 (neg2 b74) b311 b309

theorem d20289 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 48 ∨ v 16 ∨ v 190 ∨ v 42 ∨ v 192 ∨ v 120 ∨ v 377 ∨ v 376 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u5x1 (d17096 v h) b42 (neg2 b88) b376 b377
  have b122 : ¬ v 122 := u6x2 (d16883 v h) (neg2 b74) b18 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16898 v h) (neg2 b74) b18 b190 b192 b193
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d20290 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b79 : v 79 := u5x0 (d20286 v h) b75 b6 b41 b18
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b72 : v 72 := u7x1 (d15923 v h) b71 b70 b26 b18 (neg2 b25) (neg2 b17)
  have b4 : v 4 := u8x1 (d18254 v h) (neg2 b72) b26 (neg2 b79) b154 (neg2 b74) b118 b18
  have b42 : ¬ v 42 := u7x0 (d10785 v h) (neg2 b12) b75 (neg2 b4) b73 (neg2 b2) b76
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b50 : ¬ v 50 := u8x0 (d10787 v h) b73 (neg2 b2) b75 (neg2 b5) (neg2 b12) (neg2 b4) b76
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b32 : v 32 := u11x0 (d20287 v h) b50 b42 b71 (neg2 b79) (neg2 b43) (neg2 b27) b26 b6 (neg2 b25) b18
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c550 (neg2 b27) (neg2 b32) (neg2 b43)
  have b21 : v 21 := u5x1 h.g13.c1429 b18 b22 b71 b24
  have b45 : v 45 := u5x1 h.g17.c2224 b42 b70 b71 b48
  have b88 : ¬ v 88 := u10x0 (d20289 v h) b48 b16 b190 b42 b192 b120 b377 b376 b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b20 : v 20 := u11x1 (d20288 v h) b88 b50 b309 b42 b174 b210 (neg2 b79) b26 b85 b18
  have b158 : ¬ v 158 := u6x4 (d16890 v h) (neg2 b74) b18 b157 b156 b154
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  exact u5x5 h.g36.c4552 b26 b132 b42 b50 b240

theorem d20291 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : v 71 := u5x0 (d20290 v h) b75 b6 b41 b18
  have b79 : v 79 := u5x0 (d20286 v h) b75 b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b72 : ¬ v 72 := u8x1 (d18324 v h) (neg2 b71) b42 b124 b196 b6 (neg2 b69) b18
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b10 : ¬ v 10 := u9x0 (d15929 v h) b22 b70 b72 b26 b18 (neg2 b3) (neg2 b25) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b87 : ¬ v 87 := u5x3 h.g17.c2225 b42 b45 b70 b72
  have b244 : ¬ v 244 := u6x2 (d20114 v h) b45 b87 b321 b377 b41
  have b274 : v 274 := u3x1 (d16908 v h) b244 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20292 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b79 : v 79 := u5x0 (d20286 v h) b75 b6 b41 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b71 : v 71 := u5x0 (d20290 v h) b75 b6 b41 b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b42 : v 42 := u5x0 (d20291 v h) b75 b6 b41 b18
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  have b58 : ¬ v 58 := u8x0 (d18304 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b50 : ¬ v 50 := u8x0 (d18303 v h) (neg2 b42) (neg2 b43) (neg2 b11) b75 b73 (neg2 b2) b76
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b248 : ¬ v 248 := u5x0 (d17095 v h) b46 (neg2 b88) b376 b377
  have b163 : v 163 := u5x2 h.g35.c4455 b18 b127 b50 b58
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  exact u5x5 (d16971 v h) b248 b310 (neg2 b74) b311 b309

theorem d20293 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b26 : ¬ v 26 := u4x0 (d20262 v h) b6 b41 b18
  have b76 : ¬ v 76 := u4x0 (d20265 v h) b6 b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b27 : v 27 := u6x0 (d20266 v h) b76 b26 b6 (neg2 b25) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b43 : v 43 := u4x0 (d20275 v h) b6 b41 b18
  have b75 : v 75 := u4x0 (d20292 v h) b6 b41 b18
  have b88 : v 88 := u7x0 (d18339 v h) (neg2 b75) b19 b6 b154 (neg2 b74) b18
  have b72 : ¬ v 72 := u8x0 (d18289 v h) (neg2 b75) b124 b196 b160 b19 b6 (neg2 b69)
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1659 b26 b29 b70 b72
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c549 (neg2 b27) (neg2 b31) (neg2 b43)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b252 : ¬ v 252 := u5x0 (d17091 v h) b47 (neg2 b88) b376 b377
  have b216 : ¬ v 216 := u5x2 (d17260 v h) (neg2 b69) b14 b214 b215
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b180 : v 180 := u4x1 h.g42.c5747 b144 b216 b252
  have b266 : ¬ v 266 := u3x0 h.g45.c6477 (neg2 b180) b23
  have b261 : v 261 := u3x2 (d12719 v h) (neg2 b180) b14
  exact u3x3 (d19857 v h) (neg2 b261) b266 b18

theorem d20294 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ v 43 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b42 : v 42 := u8x0 (d15844 v h) b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d20295 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b111 : v 111 := u6x0 (d20294 v h) b43 (neg2 b76) (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  exact u5x5 (d17225 v h) b89 b196 (neg2 b199) b198 b197

theorem d20296 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u5x0 (d20295 v h) (neg2 b76) (neg2 b26) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b71 : ¬ v 71 := u4x0 (d20236 v h) (neg2 b76) b4 b18
  have b21 : v 21 := u5x1 h.g12.c1419 b18 (neg2 b74) b71 (neg2 b76)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b87 : v 87 := u5x0 (d20168 v h) b19 (neg2 b76) b85 b18
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  have b240 : ¬ v 240 := u5x1 (d17280 v h) b93 b239 b238 b237
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b163 : ¬ v 163 := u5x2 h.g37.c4781 b27 b132 b204 b240
  have b172 : ¬ v 172 := u5x2 h.g41.c5350 b29 b132 b204 b240
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b261 : ¬ v 261 := u3x0 (d19857 v h) b266 b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b156 : v 156 := u6x3 (d16890 v h) (neg2 b74) b18 b157 (neg2 b158) b154
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b235 : v 235 := u10x0 (d20245 v h) (neg2 b156) b163 b126 b198 b124 b196 b111 b27 b18
  exact u4x4 (d16911 v h) b274 b275 b5 (neg2 b235)

theorem d20297 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b43 : v 43 := u5x0 (d20295 v h) (neg2 b76) (neg2 b26) b41 b18
  have b111 : v 111 := u5x0 (d20296 v h) (neg2 b76) (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b5 : v 5 := u5x1 (d17743 v h) b19 b27 (neg2 b76) (neg2 b79)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b199 : v 199 := u8x2 (d15844 v h) b42 b234 (neg2 b26) b18 b127 b233 (neg2 b25)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d20298 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b75 : v 75 := u7x1 (d15558 v h) b76 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b235 : ¬ v 235 := u5x1 (d17093 v h) b43 (neg2 b88) b376 b377
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b42 : v 42 := u11x1 (d17835 v h) (neg2 b88) b43 b196 b233 b197 b127 (neg2 b26) (neg2 b77) b27 b18
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d20299 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b111 : v 111 := u5x0 (d20298 v h) b43 (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b49 : ¬ v 49 := u8x0 (d16756 v h) b75 (neg2 b30) (neg2 b25) (neg2 b6) b76 b73 (neg2 b3)
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b94 : ¬ v 94 := u4x1 (d17329 v h) b57 b327 b328
  have b87 : v 87 := u17x2 (d18200 v h) b43 (neg2 b26) b233 b125 b197 b89 b85 (neg2 b30) (neg2 b25) b75 b124 b196 (neg2 b101) b81 b76 b18
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b251 : v 251 := u4x2 (d17304 v h) b93 (neg2 b252) b250
  have b96 : v 96 := u2x1 h.g32.c4087 (neg2 b251)
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b188 : ¬ v 188 := u3x0 h.g28.c3688 (neg2 b96) b57
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  exact u4x4 (d17216 v h) b90 b188 b187 (neg2 b189)

theorem d20300 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b111 : v 111 := u5x0 (d20298 v h) b43 (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b75 : v 75 := u5x0 (d20299 v h) b43 (neg2 b26) b41 b18
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u11x2 (d18402 v h) (neg2 b30) (neg2 b42) (neg2 b26) b210 b246 b22 (neg2 b25) (neg2 b101) (neg2 b3) b18
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u5x5 h.g18.c2270 b43 b73 b46 (neg2 b87) b76

theorem d20301 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 13 ∨ v 170 ∨ v 86 ∨ ¬ v 189 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u4x4 (d16912 v h) b274 b275 (neg2 b252) b13

theorem d20302 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u5x0 (d20300 v h) b43 (neg2 b26) b41 b18
  have b111 : v 111 := u5x0 (d20298 v h) b43 (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b75 : v 75 := u5x0 (d20299 v h) b43 (neg2 b26) b41 b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b21 : v 21 := u5x1 h.g12.c1421 b18 (neg2 b74) (neg2 b75) b72
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1243 b8 (neg2 b69) b12 b80
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b88 : v 88 := u6x0 (d20301 v h) b13 b170 b86 (neg2 b189) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b254 : v 254 := u4x2 (d17312 v h) b93 (neg2 b256) b255
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b94 : v 94 := u2x1 h.g33.c4104 (neg2 b254)
  have b77 : ¬ v 77 := u11x8 (d17835 v h) (neg2 b88) b42 b43 b196 b233 b197 b127 (neg2 b26) b27 b18
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  exact u8x8 (d12259 v h) (neg2 b59) (neg2 b7) (neg2 b5) (neg2 b14) b77 b80 (neg2 b6) (neg2 b94)

theorem d20303 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b111 : v 111 := u5x0 (d20298 v h) b43 (neg2 b26) b41 b18
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b75 : v 75 := u5x0 (d20299 v h) b43 (neg2 b26) b41 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b42 : ¬ v 42 := u5x0 (d20300 v h) b43 (neg2 b26) b41 b18
  have b5 : ¬ v 5 := u5x0 (d20302 v h) b43 (neg2 b26) b41 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : ¬ v 35 := u11x4 (d18171 v h) b5 (neg2 b79) (neg2 b25) (neg2 b75) (neg2 b6) (neg2 b74) b33 b76 (neg2 b3) b18
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b199 : ¬ v 199 := u4x2 (d19531 v h) b35 b5 b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d20304 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u4x0 (d20303 v h) (neg2 b26) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u5x1 (d17898 v h) b110 (neg2 b101) (neg2 b6) b111
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b75 : v 75 := u7x1 (d15558 v h) b76 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b80 : ¬ v 80 := u10x0 (d18173 v h) b85 b27 (neg2 b25) (neg2 b75) b19 b154 (neg2 b74) b81 b18
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b88 : v 88 := u8x0 (d18182 v h) b5 b161 b156 b160 b154 (neg2 b74) b18
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b163 : ¬ v 163 := u5x2 h.g37.c4781 b27 b132 b204 b240
  have b172 : ¬ v 172 := u5x2 h.g41.c5350 b29 b132 b204 b240
  have b48 : v 48 := u5x2 h.g44.c6334 b32 b132 b204 b240
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b24 : ¬ v 24 := u4x1 h.g5.c445 (neg2 b21) (neg2 b45) (neg2 b48)
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b56 : v 56 := u5x3 h.g44.c6242 b24 b127 b163 (neg2 b256)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50) (neg2 b56)

theorem d20305 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 75 ∨ ¬ v 5 ∨ ¬ v 30 ∨ v 76 ∨ ¬ v 26 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b62 : ¬ v 62 := u4x3 h.g7.c599 (neg2 b26) (neg2 b30) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  exact u5x5 h.g21.c2917 b59 b73 b62 b75 b76

theorem d20306 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 41 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b43 : v 43 := u4x0 (d20303 v h) (neg2 b26) b41 b18
  have b74 : v 74 := u2x0 (d20155 v h) b18
  have b101 : v 101 := u3x1 (d12722 v h) b18 (neg2 b74)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u3x0 (d20218 v h) b41 b18
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u3x0 (d20293 v h) b41 b18
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b76 : ¬ v 76 := u4x0 (d20297 v h) (neg2 b26) b41 b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b79 : v 79 := u4x0 (d20304 v h) (neg2 b26) b41 b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x3 (d18413 v h) (neg2 b74) b33 b76 (neg2 b3) b18
  have b57 : ¬ v 57 := u7x2 (d17876 v h) (neg2 b25) b75 b76 (neg2 b6) b73 (neg2 b3)
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b58 : ¬ v 58 := u7x0 (d20305 v h) b75 (neg2 b5) (neg2 b30) b76 (neg2 b26) b18
  have b158 : ¬ v 158 := u6x5 (d9168 v h) b58 b356 b328 b384 b57
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b50 : v 50 := u5x3 h.g35.c4500 b18 (neg2 b122) b42 b58
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g6.c571 (neg2 b26) (neg2 b30) (neg2 b50)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

end Cached8101.EightSquare
