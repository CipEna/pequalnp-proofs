import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup36

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d19114 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : v 78 := u8x0 (d19104 v h) b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b67 : ¬ v 67 := u12x1 (d19103 v h) (neg2 b78) (neg2 b84) (neg2 b29) b80 (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b42 : ¬ v 42 := u13x0 (d19107 v h) (neg2 b29) (neg2 b78) (neg2 b79) (neg2 b2) (neg2 b41) b157 b121 b189 (neg2 b26) (neg2 b3) b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b156 : ¬ v 156 := u10x0 (d19109 v h) b42 (neg2 b29) (neg2 b2) (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b3) b106 b18
  have b73 : ¬ v 73 := u11x0 (d19111 v h) b42 (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b302 : ¬ v 302 := u2x0 (d12942 v h) (neg2 b153)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b122 : v 122 := u17x0 (d19112 v h) b274 b302 b5 (neg2 b75) b156 b42 b67 b9 (neg2 b29) b68 (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b3) b101 b18
  have b118 : v 118 := u7x0 (d19113 v h) (neg2 b122) (neg2 b33) b120 b121 (neg2 b3) b101
  have b85 : ¬ v 85 := u3x1 h.g23.c3231 (neg2 b118) b42
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d19115 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : v 78 := u8x0 (d19104 v h) b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : ¬ v 29 := u9x0 (d19114 v h) b80 (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  exact u5x5 h.g14.c1584 b25 b29 (neg2 b78) (neg2 b79) b68

theorem d19116 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b39 : ¬ v 39 := u4x3 h.g6.c528 (neg2 b29) (neg2 b31) (neg2 b37)
  exact u5x5 h.g43.c5820 b13 b39 b47 b189 b225

theorem d19117 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 31 ∨ ¬ v 37 ∨ v 27 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u5x1 h.g14.c1696 b27 (neg2 b78) b31 (neg2 b80)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b220 : ¬ v 220 := u3x1 h.g46.c6519 (neg2 b271) b32
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u6x6 (d16981 v h) (neg2 b256) b32 b315 (neg2 b78) b314 b313

theorem d19118 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b8 : ¬ v 8 := u7x3 (d15482 v h) (neg2 b41) b78 b79 b77 (neg2 b3) (neg2 b17)
  exact u9x9 (d15535 v h) b77 (neg2 b41) b78 (neg2 b70) (neg2 b20) b79 b8 (neg2 b3) (neg2 b17)

theorem d19119 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b80 : v 80 := u8x0 (d19115 v h) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b27 : ¬ v 27 := u6x0 (d19106 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b31 : ¬ v 31 := u6x0 (d19116 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  exact u14x14 (d19117 v h) (neg2 b78) b31 (neg2 b37) b27 (neg2 b42) (neg2 b29) (neg2 b80) (neg2 b2) (neg2 b41) (neg2 b76) (neg2 b26) b25 b74 b18

theorem d19120 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 27 ∨ v 42 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b371 : v 371 := u6x2 (d17078 v h) b27 (neg2 b235) b369 (neg2 b80) b370
  have b315 : v 315 := u6x2 (d16980 v h) b27 (neg2 b235) (neg2 b78) b314 b313
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b28 : v 28 := u3x2 h.g54.c7344 (neg2 b371) (neg2 b204)
  have b212 : v 212 := u2x1 h.g49.c6876 (neg2 b315)
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b11 : v 11 := u4x3 (d7918 v h) b79 b7 b15
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d19121 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 29 ∨ v 79 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b78 : v 78 := u8x0 (d19118 v h) b79 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b42 : ¬ v 42 := u10x0 (d19119 v h) (neg2 b29) (neg2 b78) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b156 : ¬ v 156 := u10x0 (d19109 v h) b42 (neg2 b29) (neg2 b2) (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b3) b106 b18
  have b80 : v 80 := u8x0 (d19115 v h) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u10x0 (d19120 v h) b27 b42 (neg2 b78) b79 (neg2 b80) (neg2 b2) (neg2 b26) b25 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u7x2 (d19101 v h) (neg2 b158) b156 (neg2 b41) b157 (neg2 b3) b101
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b153 : v 153 := u6x5 (d18973 v h) (neg2 b31) (neg2 b29) b189 (neg2 b26) (neg2 b2)
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d19122 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 78 ∨ v 152 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d19123 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u8x0 (d19115 v h) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u8x0 (d19118 v h) b79 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : ¬ v 27 := u11x0 (d19122 v h) b67 (neg2 b83) (neg2 b78) b152 (neg2 b2) (neg2 b41) b189 (neg2 b26) b25 b106
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  exact u10x10 (d19121 v h) b27 (neg2 b29) b79 (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18

theorem d19124 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b80 : v 80 := u8x0 (d19115 v h) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u8x0 (d19123 v h) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b153 : v 153 := u7x3 (d9232 v h) (neg2 b29) b189 b225 (neg2 b34) (neg2 b26) (neg2 b2)
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d19125 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 37 ∨ ¬ v 34 ∨ v 266 ∨ v 67 ∨ v 75 ∨ v 66 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b78 : v 78 := u8x0 (d19104 v h) b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b84 : ¬ v 84 := u14x0 (d19088 v h) b75 b37 b67 (neg2 b34) b266 b66 (neg2 b79) (neg2 b76) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d19126 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 48 ∨ v 37 ∨ ¬ v 34 ∨ v 67 ∨ v 66 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d19127 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 34 ∨ v 67 ∨ ¬ v 156 ∨ v 66 ∨ v 122 ∨ ¬ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2350 b44 b77 b46 b79
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d19126 v h) (neg2 b48) b37 (neg2 b34) b67 b66 (neg2 b41)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b4 : v 4 := u11x0 (d19098 v h) b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b41) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b6 : v 6 := u5x0 h.g11.c1176 b10 (neg2 b70) b75 b16
  have b7 : v 7 := u5x0 h.g38.c4926 b36 b44 b189 b225
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d19128 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b2 : ¬ v 2 := u7x0 (d19124 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b80 : v 80 := u15x0 (d19125 v h) b37 (neg2 b34) b266 b67 b75 b66 (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u17x0 (d19127 v h) (neg2 b29) (neg2 b5) (neg2 b73) (neg2 b34) b67 (neg2 b156) b66 b122 (neg2 b41) (neg2 b76) b189 (neg2 b26) (neg2 b3) b77 (neg2 b70) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b23 : v 23 := u5x3 h.g13.c1443 b20 b77 b78 (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b72 : ¬ v 72 := u5x4 h.g11.c1208 b8 b77 (neg2 b70) b14
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b13 : ¬ v 13 := u4x1 h.g0.c54 (neg2 b11) (neg2 b22) (neg2 b23)
  have b39 : v 39 := u5x1 h.g43.c5820 b13 b47 b189 b225
  have b31 : v 31 := u6x4 (d18571 v h) (neg2 b80) b250 b214 b13 b178
  exact u4x4 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34) (neg2 b39)

theorem d19129 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u7x0 (d19124 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b29 : ¬ v 29 := u7x0 (d19128 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b80 : ¬ v 80 := u5x4 h.g13.c1573 b25 b29 b66 b67
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b78 : v 78 := u8x0 (d19104 v h) b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  exact u4x4 (d19084 v h) (neg2 b78) b29 (neg2 b79) b25

theorem d19136 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 75 ∨ ¬ v 26 ∨ v 18 ∨ ¬ v 2 ∨ v 74 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : v 43 := u8x3 (d18544 v h) b75 (neg2 b2) (neg2 b26) b27 b74 b76 b18
  exact u8x8 (d18668 v h) b75 (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18

theorem d19137 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 76 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u7x7 (d19136 v h) b27 b75 (neg2 b26) b18 (neg2 b2) b74 b76

theorem d19140 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 6 ∨ ¬ v 5 ∨ v 122 ∨ v 34 ∨ ¬ v 73 ∨ v 193 ∨ v 229 ∨ ¬ v 158 ∨ v 80 ∨ v 79 ∨ v 154 ∨ v 281 ∨ ¬ v 75 ∨ ¬ v 2 ∨ ¬ v 3 ∨ v 77 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u8x4 (d18945 v h) b156 b80 b79 b154 (neg2 b158) b77 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b43 : v 43 := u17x13 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 (neg2 b5) b6 (neg2 b70) b118 b18
  have b23 : ¬ v 23 := u13x4 (d19037 v h) b4 b122 b192 b228 b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b19 : ¬ v 19 := u7x0 (d16014 v h) (neg2 b43) (neg2 b22) b77 (neg2 b5) b79 b80
  exact u12x12 (d18673 v h) b34 b281 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81

theorem d19142 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 8 ∨ v 80 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d19143 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b57 : ¬ v 57 := u7x0 (d19142 v h) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d19144 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 115 ∨ v 124 ∨ ¬ v 42 ∨ ¬ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : ¬ v 27 := u6x0 (d19106 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b31 : ¬ v 31 := u6x0 (d19116 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b163 : ¬ v 163 := u9x1 (d19056 v h) (neg2 b78) (neg2 b80) b67 (neg2 b2) b41 b189 (neg2 b26) b25
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : v 43 := u8x5 (d18547 v h) (neg2 b42) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b74 b76
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u7x4 (d18845 v h) b6 (neg2 b115) b198 (neg2 b17) b5 (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d19145 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 157 ∨ ¬ v 112 ∨ v 67 ∨ v 45 ∨ ¬ v 42 ∨ v 79 ∨ v 41 ∨ v 156 ∨ ¬ v 2 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b68 : v 68 := u5x4 h.g17.c2150 b41 b45 (neg2 b86) b67
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b16 : ¬ v 16 := u4x1 h.g3.c293 (neg2 b4) (neg2 b42) (neg2 b48)
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  exact u5x5 h.g11.c1203 b8 b77 (neg2 b70) b79 b16

theorem d19146 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 337 ∨ ¬ v 112 ∨ v 161 ∨ v 82 ∨ v 118 ∨ ¬ v 37 ∨ v 31 ∨ v 27 ∨ ¬ v 80 ∨ v 85 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b36 : v 36 := u3x2 h.g22.c3188 (neg2 b112) (neg2 b84)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b160 : v 160 := u5x4 (d17169 v h) b85 (neg2 b163) b161 b162
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b6 : v 6 := u3x2 h.g26.c3501 (neg2 b160) (neg2 b70)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b252 : ¬ v 252 := u6x0 (d17077 v h) b31 b371 b369 (neg2 b80) b370
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d19147 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b27 : ¬ v 27 := u6x0 (d19106 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b31 : ¬ v 31 := u6x0 (d19116 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b78 : ¬ v 78 := u17x0 (d19144 v h) (neg2 b115) b124 (neg2 b42) (neg2 b80) b41 (neg2 b29) (neg2 b75) (neg2 b2) b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b261 : ¬ v 261 := u17x0 (d19146 v h) b337 (neg2 b112) b161 b82 b118 (neg2 b37) b31 b27 (neg2 b80) b85 (neg2 b29) (neg2 b75) (neg2 b3) b25 (neg2 b70) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u12x1 (d19145 v h) (neg2 b158) (neg2 b112) b67 b45 (neg2 b42) b79 b41 b156 (neg2 b2) b77 (neg2 b70)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b86 : ¬ v 86 := u5x2 h.g17.c2151 b41 b45 b67 (neg2 b88)
  have b46 : v 46 := u5x2 h.g17.c2160 b41 b45 b67 (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d19148 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 6 ∨ ¬ v 73 ∨ v 30 ∨ ¬ v 157 ∨ ¬ v 80 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b11 : v 11 := u5x1 (d18838 v h) b22 (neg2 b80) b30 (neg2 b75)
  have b72 : v 72 := u5x4 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75)
  have b12 : v 12 := u8x6 (d16851 v h) (neg2 b75) (neg2 b73) b22 b247 b211 b139 b6
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d19149 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 27 ∨ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b42 : ¬ v 42 := u10x0 (d19147 v h) b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b261 : ¬ v 261 := u10x0 (d19120 v h) b27 b42 (neg2 b78) b79 (neg2 b80) (neg2 b2) (neg2 b26) b25 b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b157 : v 157 := u15x7 (d19054 v h) (neg2 b78) (neg2 b158) (neg2 b80) (neg2 b29) b67 (neg2 b2) b41 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b73 : v 73 := u11x0 (d18974 v h) b31 b189 b67 (neg2 b83) (neg2 b80) (neg2 b26) (neg2 b2) b153 b25 b74
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : v 43 := u11x5 (d18767 v h) (neg2 b13) b27 b6 (neg2 b2) (neg2 b26) b118 b76 (neg2 b158) b74 b18
  have b22 : v 22 := u9x0 (d19148 v h) b6 (neg2 b73) b30 (neg2 b157) (neg2 b80) (neg2 b75) (neg2 b2) b18
  have b46 : ¬ v 46 := u4x3 h.g5.c436 (neg2 b19) (neg2 b22) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2349 b77 b46 b79 (neg2 b88)
  have b45 : v 45 := u5x1 h.g17.c2160 b41 b46 b67 (neg2 b88)
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b5 : v 5 := u3x1 (d8738 v h) b35 (neg2 b19)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d19150 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 78 ∨ v 27 ∨ v 42 ∨ ¬ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b371 : v 371 := u6x2 (d17078 v h) b27 (neg2 b235) b369 (neg2 b80) b370
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b28 : v 28 := u3x2 h.g54.c7344 (neg2 b371) (neg2 b204)
  have b36 : ¬ v 36 := u4x3 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b34)
  have b32 : v 32 := u3x2 h.g46.c6519 (neg2 b271) (neg2 b220)
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  exact u4x4 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34) (neg2 b40)

theorem d19151 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 86 ∨ v 116 ∨ v 152 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d19152 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 73 ∨ v 153 ∨ ¬ v 115 ∨ v 124 ∨ v 78 ∨ v 234 ∨ v 126 ∨ v 162 ∨ v 198 ∨ v 160 ∨ ¬ v 75 ∨ v 189 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b6 : ¬ v 6 := u6x3 (d13014 v h) b78 b25 (neg2 b115) (neg2 b70) (neg2 b5)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d19153 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 66 ∨ ¬ v 73 ∨ ¬ v 115 ∨ v 124 ∨ v 266 ∨ v 234 ∨ v 126 ∨ v 162 ∨ v 198 ∨ v 160 ∨ ¬ v 75 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  exact u7x7 (d18845 v h) b6 (neg2 b115) b198 (neg2 b17) (neg2 b199) b5 (neg2 b70)

theorem d19154 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 73 ∨ v 30 ∨ v 153 ∨ ¬ v 115 ∨ v 124 ∨ ¬ v 157 ∨ v 78 ∨ v 234 ∨ v 126 ∨ v 162 ∨ v 198 ∨ v 160 ∨ ¬ v 80 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 189 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b6 : ¬ v 6 := u6x3 (d13014 v h) b78 b25 (neg2 b115) (neg2 b70) (neg2 b5)
  have b22 : ¬ v 22 := u16x1 (d19152 v h) (neg2 b5) (neg2 b73) b153 (neg2 b115) b124 b78 b234 b126 b162 b198 b160 (neg2 b75) b189 b25 (neg2 b70)
  exact u9x9 (d19148 v h) b22 b6 (neg2 b73) b30 (neg2 b157) (neg2 b80) (neg2 b75) (neg2 b2) b18

theorem d19155 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 27 ∨ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u11x0 (d19149 v h) b27 b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u10x0 (d19147 v h) b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b261 : ¬ v 261 := u11x0 (d19150 v h) b78 b27 b42 (neg2 b80) b79 b41 (neg2 b26) b25 b101 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u9x0 (d19151 v h) b86 b116 b152 (neg2 b29) (neg2 b2) b189 (neg2 b26) b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b73 : v 73 := u11x0 (d18974 v h) b31 b189 b67 (neg2 b83) (neg2 b80) (neg2 b26) (neg2 b2) b153 b25 b74
  have b5 : ¬ v 5 := u20x0 (d19154 v h) (neg2 b73) b30 b153 (neg2 b115) b124 (neg2 b157) b78 b234 b126 b162 b198 b160 (neg2 b80) (neg2 b75) (neg2 b2) b189 b25 (neg2 b70) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u15x1 (d19153 v h) b5 (neg2 b73) (neg2 b115) b124 b266 b234 b126 b162 b198 b160 (neg2 b75) (neg2 b17) (neg2 b3) (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b6 : v 6 := u7x0 (d18845 v h) (neg2 b115) b198 (neg2 b17) (neg2 b199) b5 (neg2 b70)
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b230 : ¬ v 230 := u8x0 (d9093 v h) b43 b42 b376 b348 b320 b85 (neg2 b199)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d19156 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b42 : ¬ v 42 := u10x0 (d19147 v h) b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b67 : ¬ v 67 := u9x0 (d19151 v h) b86 b116 b152 (neg2 b29) (neg2 b2) b189 (neg2 b26) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u11x0 (d19149 v h) b27 b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b261 : ¬ v 261 := u11x0 (d19150 v h) b78 b27 b42 (neg2 b80) b79 b41 (neg2 b26) b25 b101 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b34 : v 34 := u11x0 (d19155 v h) b27 b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b153 : v 153 := u8x6 (d18692 v h) (neg2 b34) (neg2 b26) (neg2 b2) b27 b189 b76 b74
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b358 : ¬ v 358 := u2x0 (d12940 v h) (neg2 b153)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b68 : v 68 := u5x4 h.g15.c1825 b33 b37 (neg2 b82) b67
  have b40 : v 40 := u5x4 h.g15.c1827 b33 b37 (neg2 b82) b67
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b256 : ¬ v 256 := u4x2 (d16909 v h) b274 b275 b15
  exact u4x4 (d17055 v h) b256 (neg2 b68) b359 b358

theorem d19157 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b42 : ¬ v 42 := u10x0 (d19147 v h) b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b67 : ¬ v 67 := u9x0 (d19151 v h) b86 b116 b152 (neg2 b29) (neg2 b2) b189 (neg2 b26) b101
  have b27 : v 27 := u10x0 (d19156 v h) b79 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d19158 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 27 ∨ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u9x0 (d19157 v h) b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b87 : ¬ v 87 := u5x3 h.g18.c2306 b43 b45 b74 b76
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b86 : v 86 := u4x2 (d11926 v h) b41 b87 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b67 : v 67 := u5x3 h.g17.c2150 b41 b45 (neg2 b86) b68
  have b158 : ¬ v 158 := u12x9 (d18919 v h) b154 b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) b76 b101 b74
  have b261 : ¬ v 261 := u11x0 (d19071 v h) (neg2 b67) (neg2 b2) b80 (neg2 b79) b41 (neg2 b26) (neg2 b3) b25 b106 b18
  exact u2x2 (d12718 v h) b261 b158

theorem d19159 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ v 41 ∨ ¬ v 75 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d19160 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b79 : v 79 := u9x0 (d19157 v h) b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b78 : v 78 := u8x0 (d19159 v h) b80 b41 (neg2 b75) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b42 : ¬ v 42 := u11x0 (d19158 v h) b27 b80 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u10x1 (d19110 v h) b107 b42 (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b26) b25 b74 b18
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  exact u2x2 (d12718 v h) b261 b158

theorem d19161 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b79 : v 79 := u9x0 (d19157 v h) b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u8x0 (d19159 v h) b80 b41 (neg2 b75) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : v 27 := u10x0 (d19160 v h) b80 b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b67 : v 67 := u7x2 (d18985 v h) (neg2 b27) b189 (neg2 b26) (neg2 b2) b153 b25
  exact u3x3 (d13988 v h) b5 b106 (neg2 b67)

theorem d19162 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b79 : v 79 := u9x0 (d19157 v h) b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b80 : v 80 := u9x0 (d19161 v h) b41 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b67 : ¬ v 67 := u9x0 (d19151 v h) b86 b116 b152 (neg2 b29) (neg2 b2) b189 (neg2 b26) b101
  exact u8x8 (d18971 v h) (neg2 b34) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25

theorem d19163 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 84 ∨ v 27 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u8x0 (d19162 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b13 : ¬ v 13 := u8x2 (d18547 v h) (neg2 b42) (neg2 b29) (neg2 b2) (neg2 b26) b43 b74 b76
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b87 : ¬ v 87 := u5x3 h.g18.c2306 b43 b45 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b78 : v 78 := u7x2 (d15478 v h) (neg2 b41) b80 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b33 : ¬ v 33 := u4x0 h.g7.c622 (neg2 b39) (neg2 b41) (neg2 b47)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b110 : v 110 := u5x2 (d17375 v h) b20 (neg2 b73) b111 b112
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b162 : v 162 := u7x1 (d18632 v h) (neg2 b79) (neg2 b163) b160 b43 b27 b106
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b35 : v 35 := u3x2 h.g26.c3520 (neg2 b162) (neg2 b84)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b19 : ¬ v 19 := u14x1 (d18637 v h) (neg2 b35) b12 (neg2 b22) (neg2 b84) b158 b228 b192 b4 (neg2 b2) b190 b226 (neg2 b5) (neg2 b70)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b235 : v 235 := u5x4 h.g39.c5037 b20 b127 b44 (neg2 b204)
  exact u6x6 (d17021 v h) b19 (neg2 b235) b337 b338 b339 (neg2 b75)

theorem d19165 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u8x2 (d12602 v h) (neg2 b17) (neg2 b41) b80 (neg2 b3) (neg2 b70) b78 b77
  exact u5x5 h.g13.c1439 b20 b77 b78 (neg2 b75) b80

theorem d19166 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 84 ∨ ¬ v 41 ∨ v 9 ∨ ¬ v 75 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b172 : ¬ v 172 := u5x2 h.g40.c5161 b9 b37 b189 b225
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19167 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u8x0 (d19162 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b78 : v 78 := u8x0 (d19165 v h) b80 (neg2 b41) (neg2 b75) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u9x0 (d19166 v h) (neg2 b84) (neg2 b41) b9 (neg2 b75) b189 (neg2 b17) (neg2 b3) (neg2 b70)
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b42 : ¬ v 42 := u11x0 (d19163 v h) (neg2 b84) b27 b80 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b261 : ¬ v 261 := u10x1 (d19110 v h) b107 b42 (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b26) b25 b74 b18
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  exact u2x2 (d12718 v h) b261 b158

theorem d19168 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b41 : v 41 := u8x0 (d19162 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : v 78 := u8x0 (d19165 v h) b80 (neg2 b41) (neg2 b75) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b37 : v 37 := u9x0 (d19166 v h) (neg2 b84) (neg2 b41) b9 (neg2 b75) b189 (neg2 b17) (neg2 b3) (neg2 b70)
  have b27 : v 27 := u9x0 (d19167 v h) b80 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u6x1 (d19106 v h) (neg2 b27) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b43 : v 43 := u5x2 h.g36.c4682 b5 b35 b189 b225
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  exact u7x7 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196 b5

theorem d19169 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 124 ∨ v 31 ∨ ¬ v 42 ∨ v 27 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  exact u8x8 (d18547 v h) (neg2 b42) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76

theorem d19170 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 78 ∨ v 79 ∨ v 77 ∨ ¬ v 41 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u9x4 (d15535 v h) b77 (neg2 b41) b78 (neg2 b70) b79 b8 (neg2 b3) (neg2 b17)
  exact u8x8 (d15433 v h) b77 b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)

theorem d19171 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u7x3 (d15482 v h) (neg2 b41) b78 b79 b77 (neg2 b3) (neg2 b17)
  exact u8x8 (d19170 v h) b8 b78 b79 b77 (neg2 b41) (neg2 b70) (neg2 b17) (neg2 b3)

theorem d19172 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 27 ∨ ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b31 : ¬ v 31 := u6x0 (d19116 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  exact u14x14 (d19169 v h) (neg2 b78) b124 b31 (neg2 b42) b27 (neg2 b80) (neg2 b41) (neg2 b29) (neg2 b75) (neg2 b2) b76 (neg2 b26) (neg2 b17) b74

theorem d19173 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 86 ∨ v 27 ∨ ¬ v 83 ∨ v 152 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b35 : v 35 := u5x0 h.g16.c1927 b73 b74 (neg2 b83) b76
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b153 : v 153 := u6x5 (d18973 v h) (neg2 b31) (neg2 b29) b189 (neg2 b26) (neg2 b2)
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b87 : v 87 := u2x1 h.g25.c3441 (neg2 b151)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b43 : v 43 := u5x0 h.g18.c2279 (neg2 b85) b74 (neg2 b87) b76
  exact u4x4 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41) (neg2 b43)

theorem d19174 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 34 ∨ v 229 ∨ v 121 ∨ ¬ v 158 ∨ v 42 ∨ v 196 ∨ v 160 ∨ v 124 ∨ v 234 ∨ v 126 ∨ v 162 ∨ v 198 ∨ v 27 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b230 : v 230 := u13x1 (d18770 v h) b42 b34 b27 b6 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18
  have b13 : ¬ v 13 := u11x0 (d18767 v h) b27 b6 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18
  have b194 : ¬ v 194 := u5x3 h.g35.c4523 b18 b34 b42 (neg2 b230)
  have b94 : v 94 := u5x0 (d16901 v h) b226 (neg2 b230) b228 b229
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d19175 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 229 ∨ v 121 ∨ ¬ v 158 ∨ v 42 ∨ v 196 ∨ v 160 ∨ v 124 ∨ v 27 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b73 : ¬ v 73 := u21x0 (d19174 v h) b34 b229 b121 (neg2 b158) b42 b196 b160 b124 b234 b126 b162 b198 b27 (neg2 b41) (neg2 b2) b76 (neg2 b26) (neg2 b3) b74 b18
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d19176 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 79 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u8x0 (d19168 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u8x0 (d19162 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b42 : ¬ v 42 := u13x0 (d19172 v h) b27 (neg2 b78) (neg2 b80) (neg2 b41) (neg2 b29) (neg2 b75) (neg2 b2) b76 b189 (neg2 b26) (neg2 b17) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u10x0 (d19120 v h) b27 b42 (neg2 b78) b79 (neg2 b80) (neg2 b2) (neg2 b26) b25 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u14x0 (d19173 v h) b86 b27 (neg2 b83) b152 (neg2 b80) (neg2 b41) (neg2 b29) (neg2 b2) b76 b189 (neg2 b26) b74 b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b34 : v 34 := u17x0 (d19175 v h) b229 b121 (neg2 b158) b42 b196 b160 b124 b27 (neg2 b80) (neg2 b41) (neg2 b2) b76 (neg2 b26) (neg2 b3) b74 b18
  have b153 : v 153 := u8x6 (d18971 v h) (neg2 b34) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b151 : v 151 := u4x3 (d17160 v h) b86 (neg2 b153) b152
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d19177 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u8x0 (d19168 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b41 : v 41 := u8x0 (d19162 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : v 27 := u9x0 (d19176 v h) b79 (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  exact u11x11 (d19122 v h) (neg2 b27) b67 (neg2 b83) (neg2 b78) b152 (neg2 b2) (neg2 b41) b189 (neg2 b26) b25 b106

theorem d19178 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b80 : v 80 := u8x0 (d19168 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u8x0 (d19177 v h) (neg2 b29) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b153 : v 153 := u7x3 (d9232 v h) (neg2 b29) b189 b225 (neg2 b34) (neg2 b26) (neg2 b2)
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d19179 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ v 29 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g14.c1582 b25 b29 (neg2 b78) (neg2 b80)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d19180 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 107 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 80 ∨ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b34 : ¬ v 34 := u6x2 (d18563 v h) (neg2 b31) (neg2 b42) (neg2 b2) (neg2 b26) b189
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b39 : v 39 := u5x1 h.g43.c5820 b13 b47 b189 b225
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b153 : ¬ v 153 := u4x1 (d17162 v h) (neg2 b66) b152 b151
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d19181 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 86 ∨ v 27 ∨ ¬ v 80 ∨ v 29 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b153 : v 153 := u8x6 (d18692 v h) (neg2 b34) (neg2 b26) (neg2 b2) b27 b189 b76 b74
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d19182 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 33 ∨ ¬ v 80 ∨ v 111 ∨ v 29 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b42 : ¬ v 42 := u11x0 (d19180 v h) (neg2 b107) (neg2 b5) (neg2 b31) (neg2 b80) b29 (neg2 b2) b189 (neg2 b26) b25 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b115 : v 115 := u12x0 (d19181 v h) b86 b27 (neg2 b80) b29 (neg2 b2) b76 b189 (neg2 b26) b25 b101 b74
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38) (neg2 b39)

theorem d19183 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b27 : v 27 := u12x0 (d19182 v h) b33 (neg2 b80) b111 b29 (neg2 b2) b76 b189 (neg2 b26) b25 b101 b74
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b115 : v 115 := u3x2 (d16321 v h) (neg2 b66) b116
  have b151 : v 151 := u4x3 (d17162 v h) (neg2 b66) (neg2 b153) b152
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  exact u2x2 h.g25.c3441 (neg2 b151) b87

theorem d19184 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u13x0 (d19183 v h) b41 b29 (neg2 b75) (neg2 b2) b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b80 : v 80 := u8x1 (d19159 v h) b78 b41 (neg2 b75) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : v 66 := u5x2 h.g13.c1576 b25 b29 (neg2 b79) (neg2 b80)
  exact u3x3 (d16321 v h) (neg2 b66) b116 b115

theorem d19185 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 41 ∨ v 29 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u7x1 (d19095 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  exact u4x4 (d19179 v h) (neg2 b78) (neg2 b80) b29 b25

theorem d19186 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b29 : ¬ v 29 := u7x0 (d19178 v h) (neg2 b2) b189 (neg2 b26) b25 b74 b18
  have b41 : v 41 := u12x0 (d19184 v h) b29 (neg2 b75) (neg2 b2) b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b79 : v 79 := u7x0 (d19185 v h) (neg2 b41) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b80 : v 80 := u8x1 (d19165 v h) b78 (neg2 b41) (neg2 b75) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : v 66 := u5x2 h.g13.c1576 b25 b29 (neg2 b79) (neg2 b80)
  exact u3x3 (d16321 v h) (neg2 b66) b116 b115

theorem d19187 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 127 ∨ v 199 ∨ v 43 ∨ v 6 ∨ v 163 ∨ ¬ v 45 ∨ v 27 ∨ v 111 ∨ v 37 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b235 : v 235 := u5x4 h.g40.c5314 b21 b37 b163 b199
  have b44 : ¬ v 44 := u4x2 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b45)
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  exact u5x5 (d10432 v h) b44 (neg2 b127) b43 (neg2 b204) (neg2 b235)

theorem d19188 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 79 ∨ v 41 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b156 : ¬ v 156 := u6x0 (d19063 v h) b116 b111 b41 b25 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b157 : v 157 := u11x7 (d19062 v h) b156 (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 (neg2 b26) (neg2 b3) b101
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b33 : v 33 := u7x2 (d18960 v h) b67 (neg2 b34) (neg2 b26) b68 b66 b25
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b75 : v 75 := u15x0 (d19187 v h) (neg2 b127) b199 b43 b6 b163 (neg2 b45) b27 b111 b37 b76 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19189 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 45 ∨ ¬ v 42 ∨ v 33 ∨ v 156 ∨ v 116 ∨ v 41 ∨ v 37 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b47 : v 47 := u5x3 h.g17.c2148 b41 b45 b66 (neg2 b88)
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d19190 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 33 ∨ v 156 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b157 : v 157 := u11x7 (d19062 v h) b156 (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 (neg2 b26) (neg2 b3) b101
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d19191 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 115 ∨ v 33 ∨ v 156 ∨ v 116 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u10x10 (d19189 v h) b115 b45 (neg2 b42) b33 b156 b116 b41 b37 (neg2 b34) b2

theorem d19192 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 153 ∨ v 31 ∨ ¬ v 39 ∨ ¬ v 44 ∨ v 178 ∨ ¬ v 82 ∨ ¬ v 80 ∨ v 79 ∨ v 189 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : ¬ v 14 := u8x6 (d18071 v h) (neg2 b47) (neg2 b44) (neg2 b82) (neg2 b70) b77 (neg2 b39) b79
  have b36 : ¬ v 36 := u4x0 h.g7.c637 (neg2 b39) (neg2 b44) (neg2 b47)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  exact u4x4 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44) (neg2 b47)

theorem d19193 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 27 ∨ v 370 ∨ v 132 ∨ v 43 ∨ v 28 ∨ ¬ v 80 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b240 : v 240 := u5x4 h.g37.c4793 b27 b132 b43 (neg2 b199)
  exact u6x6 (d17079 v h) (neg2 b240) b28 b371 b369 (neg2 b80) b370

theorem d19194 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 370 ∨ v 28 ∨ v 7 ∨ v 31 ∨ ¬ v 67 ∨ ¬ v 80 ∨ v 330 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b252 : v 252 := u4x0 (d17006 v h) (neg2 b67) b330 b331
  exact u6x6 (d17077 v h) (neg2 b252) b31 b371 b369 (neg2 b80) b370

theorem d19195 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b156 : ¬ v 156 := u6x0 (d19063 v h) b116 b111 b41 b25 b18
  have b78 : ¬ v 78 := u9x0 (d19188 v h) b79 b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b115 : ¬ v 115 := u10x0 (d19190 v h) b33 b156 b41 (neg2 b29) (neg2 b34) b2 (neg2 b26) (neg2 b3) b101
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b44 : v 44 := u5x0 h.g18.c2331 b77 b78 b79 (neg2 b88)
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b47 : ¬ v 47 := u12x0 (d19192 v h) b153 b31 (neg2 b39) (neg2 b44) b178 (neg2 b82) (neg2 b80) b79 b189 b77 (neg2 b70)
  have b45 : v 45 := u5x1 h.g17.c2148 b41 b66 b47 (neg2 b88)
  have b7 : ¬ v 7 := u4x0 h.g1.c131 (neg2 b9) (neg2 b44) (neg2 b45)
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : v 15 := u4x2 (d7903 v h) b78 b7 (neg2 b67)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b32 : ¬ v 32 := u4x3 h.g1.c81 (neg2 b9) (neg2 b15) (neg2 b29)
  have b48 : ¬ v 48 := u4x3 h.g1.c137 (neg2 b9) (neg2 b15) (neg2 b45)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b204 : ¬ v 204 := u9x0 (d19194 v h) b370 b28 b7 b31 (neg2 b67) (neg2 b80) b330 b369
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b64 : v 64 := u5x4 h.g44.c6336 b32 b132 b48 b204
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  exact u4x4 h.g2.c186 (neg2 b5) (neg2 b15) (neg2 b59) (neg2 b64)

theorem d19196 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 41 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : v 79 := u8x0 (d19195 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b67 : ¬ v 67 := u10x0 (d19087 v h) (neg2 b34) b2 (neg2 b79) b41 b157 (neg2 b26) (neg2 b3) b25 b101
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b156 : v 156 := u11x0 (d19062 v h) (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 b157 (neg2 b26) (neg2 b3) b101
  have b33 : v 33 := u8x4 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b67 b66 b25
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b163 : ¬ v 163 := u7x1 (d19070 v h) (neg2 b78) b161 b27 b115 b41 b25
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b235 : v 235 := u5x4 h.g40.c5314 b21 b37 b163 b199
  have b349 : v 349 := u5x4 (d17044 v h) b43 (neg2 b235) (neg2 b87) b348
  have b194 : v 194 := u5x3 h.g36.c4710 b6 b122 b43 (neg2 b235)
  exact u3x3 h.g52.c7160 (neg2 b349) (neg2 b194) b42

theorem d19198 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 34 ∨ v 76 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b43 : v 43 := u7x3 (d18583 v h) b75 (neg2 b42) (neg2 b26) b27 b74 b76
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d19200 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 44 ∨ v 67 ∨ v 86 ∨ ¬ v 35 ∨ v 75 ∨ v 151 ∨ v 41 ∨ v 66 ∨ v 76 ∨ v 189 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : v 43 := u5x0 h.g18.c2303 b45 b74 b75 b76
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : v 153 := u5x2 h.g38.c4908 b7 b36 b189 b225
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d19201 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 10 ∨ v 80 ∨ v 78 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b61 : ¬ v 61 := u4x3 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  exact u5x5 h.g21.c3040 b60 b61 b78 b63 b80

theorem d19202 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ v 41 ∨ v 37 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b6 : ¬ v 6 := u6x3 (d12346 v h) b80 b77 (neg2 b5) (neg2 b35) b78
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b14 : ¬ v 14 := u8x0 (d19201 v h) (neg2 b10) b80 b78 b41 (neg2 b17) (neg2 b3) b25
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d19203 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 88 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 5 ∨ v 153 ∨ v 41 ∨ v 66 ∨ v 76 ∨ v 189 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : v 43 := u5x0 h.g18.c2303 b45 b74 b75 b76
  have b47 : v 47 := u5x3 h.g17.c2148 b41 b45 b66 (neg2 b88)
  have b39 : ¬ v 39 := u4x1 h.g7.c633 (neg2 b35) (neg2 b43) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19204 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 42 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 5 ∨ v 112 ∨ ¬ v 9 ∨ v 153 ∨ v 178 ∨ v 116 ∨ ¬ v 80 ∨ v 78 ∨ v 41 ∨ ¬ v 29 ∨ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b157 : v 157 := u5x4 (d19061 v h) (neg2 b67) b116 b2 b41
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : v 45 := u11x0 (d19203 v h) (neg2 b88) (neg2 b35) b75 (neg2 b5) b153 b41 b66 b76 b189 b74
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  have b47 : v 47 := u5x3 h.g18.c2337 b44 b77 b78 (neg2 b88)
  have b31 : ¬ v 31 := u4x1 h.g6.c556 (neg2 b29) (neg2 b45) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c136 (neg2 b9) (neg2 b45) (neg2 b47)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b6 : ¬ v 6 := u9x7 (d18574 v h) (neg2 b39) b179 b251 b215 (neg2 b35) (neg2 b5) b178 (neg2 b70)
  have b4 : ¬ v 4 := u10x2 (d18514 v h) b75 b43 (neg2 b34) b122 b6 b74 b76 (neg2 b17) (neg2 b3)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19205 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 67 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 111 ∨ v 86 ∨ v 151 ∨ v 41 ∨ v 66 ∨ v 76 ∨ v 189 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b44 : ¬ v 44 := u12x1 (d19200 v h) b45 b67 b86 (neg2 b35) b75 b151 b41 b66 b76 b189 b74
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  exact u3x3 h.g22.c3181 (neg2 b111) (neg2 b87) b44

theorem d19206 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 168 ∨ v 202 ∨ v 203 ∨ v 7 ∨ ¬ v 44 ∨ v 43 ∨ ¬ v 45 ∨ v 42 ∨ v 75 ∨ v 163 ∨ v 27 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 37 ∨ v 266 ∨ v 122 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b8 : ¬ v 8 := u4x0 h.g3.c299 (neg2 b10) (neg2 b44) (neg2 b45)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g40.c5314 b21 b37 b163 b199
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b204 : v 204 := u5x3 h.g37.c4800 b27 (neg2 b127) b168 (neg2 b235)
  exact u5x5 (d17233 v h) b7 b203 b201 (neg2 b204) b202

theorem d19207 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 45 ∨ v 67 ∨ v 75 ∨ v 86 ∨ ¬ v 80 ∨ v 78 ∨ ¬ v 79 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ ¬ v 29 ∨ v 266 ∨ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b7 : ¬ v 7 := u4x0 h.g1.c131 (neg2 b9) (neg2 b44) (neg2 b45)
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b6 : v 6 := u24x0 (d19206 v h) b168 b202 b203 b7 (neg2 b44) b43 (neg2 b45) b42 b75 b163 b27 b376 b348 b320 b85 b37 b266 b122 b76 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b13 : v 13 := u4x1 (d7905 v h) b78 b7 (neg2 b68)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b12 : v 12 := u7x4 (d14020 v h) b230 b14 (neg2 b13) b194 (neg2 b11) b122
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d19208 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 88 ∨ ¬ v 45 ∨ v 67 ∨ v 42 ∨ ¬ v 35 ∨ ¬ v 111 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 126 ∨ v 125 ∨ v 153 ∨ v 86 ∨ ¬ v 80 ∨ v 78 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 37 ∨ ¬ v 29 ∨ v 266 ∨ v 2 ∨ v 189 ∨ ¬ v 17 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b47 : v 47 := u5x3 h.g18.c2337 b44 b77 b78 (neg2 b88)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b31 : ¬ v 31 := u4x1 h.g6.c556 (neg2 b29) (neg2 b45) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c136 (neg2 b9) (neg2 b45) (neg2 b47)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b6 : ¬ v 6 := u9x7 (d18574 v h) (neg2 b39) b179 b251 b215 (neg2 b35) (neg2 b5) b178 (neg2 b70)
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19209 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b79 : v 79 := u8x0 (d19195 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b78 : ¬ v 78 := u8x0 (d19196 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b80 : v 80 := u10x0 (d19202 v h) b78 b41 b37 b76 (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b67 : ¬ v 67 := u22x0 (d19204 v h) b42 (neg2 b35) b75 (neg2 b5) b112 (neg2 b9) b153 b178 b116 (neg2 b80) b78 b41 (neg2 b29) b2 b76 b189 (neg2 b17) (neg2 b3) b77 (neg2 b70) b74
  have b45 : v 45 := u12x0 (d19205 v h) b67 (neg2 b35) b75 (neg2 b111) b86 b151 b41 b66 b76 b189 b74
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b88 : v 88 := u23x0 (d19207 v h) (neg2 b45) b67 b75 b86 (neg2 b80) b78 (neg2 b79) b376 b348 b320 b85 (neg2 b29) b266 b2 b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b44 : v 44 := u27x0 (d19208 v h) (neg2 b88) (neg2 b45) b67 b42 (neg2 b35) (neg2 b111) (neg2 b5) (neg2 b73) b126 b125 b153 b86 (neg2 b80) b78 b376 b348 b320 b85 b37 (neg2 b29) b266 b2 b189 (neg2 b17) b77 (neg2 b70)
  have b7 : ¬ v 7 := u4x0 h.g1.c131 (neg2 b9) (neg2 b44) (neg2 b45)
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b6 : v 6 := u24x0 (d19206 v h) b168 b202 b203 b7 (neg2 b44) b43 (neg2 b45) b42 b75 b163 b27 b376 b348 b320 b85 b37 b266 b122 b76 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b31 : v 31 := u21x0 (d18575 v h) (neg2 b88) (neg2 b35) b37 b10 b85 b77 (neg2 b5) b178 (neg2 b73) (neg2 b34) b2 b4 (neg2 b26) b19 (neg2 b6) b43 b27 (neg2 b70) b33 b18
  have b13 : v 13 := u4x1 (d7905 v h) b78 b7 (neg2 b68)
  exact u4x4 h.g0.c80 (neg2 b9) (neg2 b13) (neg2 b29) (neg2 b31)

theorem d19210 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 20 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 234 ∨ v 198 ∨ v 233 ∨ v 197 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : v 199 := u5x3 h.g40.c5314 b21 b37 b163 b235
  have b53 : v 53 := u5x3 h.g41.c5320 b21 b37 b163 b235
  have b196 : v 196 := u6x2 (d17229 v h) b19 (neg2 b73) (neg2 b199) b198 b197
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u3x3 (d12737 v h) b50 b101 (neg2 b90)

theorem d19211 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b79 : v 79 := u8x0 (d19195 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b78 : ¬ v 78 := u8x0 (d19196 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u10x0 (d19202 v h) b78 b41 b37 b76 (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b75 : v 75 := u8x0 (d19209 v h) b41 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b7 : ¬ v 7 := u14x0 (d19210 v h) (neg2 b20) b163 (neg2 b5) (neg2 b73) b234 b198 b233 b197 (neg2 b9) b37 (neg2 b29) (neg2 b26) b101
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d19212 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 9 ∨ v 193 ∨ v 229 ∨ ¬ v 67 ∨ v 75 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b12 : v 12 := u11x1 (d18428 v h) (neg2 b67) b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d19213 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 67 ∨ v 75 ∨ v 80 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b43 : ¬ v 43 := u14x0 (d19212 v h) (neg2 b9) b193 b229 (neg2 b67) b75 (neg2 b41) (neg2 b29) b2 b76 (neg2 b26) (neg2 b3) (neg2 b70) b74
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b33 : ¬ v 33 := u6x1 (d17513 v h) (neg2 b6) b153 b189 (neg2 b70) (neg2 b3)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u14x14 (d18572 v h) b80 (neg2 b88) (neg2 b35) b77 (neg2 b5) (neg2 b73) (neg2 b158) b19 (neg2 b6) b43 b27 (neg2 b70) b81 b18

theorem d19214 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 75 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b153 : v 153 := u10x0 (d19213 v h) (neg2 b67) b75 b80 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19215 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 78 ∨ v 80 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b67 : ¬ v 67 := u10x0 (d19214 v h) b75 (neg2 b78) b80 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b33 : v 33 := u8x4 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b67 b66 b25
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d19216 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 198 ∨ v 162 ∨ v 234 ∨ v 35 ∨ v 196 ∨ v 160 ∨ ¬ v 73 ∨ v 233 ∨ v 161 ∨ v 197 ∨ ¬ v 67 ∨ ¬ v 9 ∨ ¬ v 75 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b43 : v 43 := u8x5 (d18721 v h) (neg2 b29) (neg2 b42) b35 (neg2 b26) (neg2 b34) b76 b74
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d19217 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ v 81 ∨ v 45 ∨ v 196 ∨ v 124 ∨ v 27 ∨ ¬ v 88 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 158 ∨ v 226 ∨ v 190 ∨ v 118 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b19 : v 19 := u11x6 (d18536 v h) (neg2 b79) b196 b124 (neg2 b158) (neg2 b88) (neg2 b73) b43 b27 b81 b18
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b6 : ¬ v 6 := u4x1 h.g2.c198 (neg2 b3) (neg2 b17) (neg2 b19)
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b4 : v 4 := u12x5 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b190 b226 b6 b43 (neg2 b70) b118
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d19218 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 45 ∨ v 196 ∨ v 160 ∨ v 124 ∨ ¬ v 67 ∨ ¬ v 9 ∨ ¬ v 75 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b42 : ¬ v 42 := u23x0 (d19216 v h) b198 b162 b234 b35 b196 b160 (neg2 b73) b233 b161 b197 (neg2 b67) (neg2 b9) (neg2 b75) (neg2 b41) (neg2 b29) (neg2 b34) b2 b76 (neg2 b26) (neg2 b3) b74 b18
  have b43 : v 43 := u23x0 (d19217 v h) b42 b81 b45 b196 b124 b27 (neg2 b88) b228 b192 b120 (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b158) b226 b190 b118 b76 (neg2 b26) (neg2 b3) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  exact u4x4 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21) (neg2 b22)

theorem d19219 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 35 ∨ v 196 ∨ v 124 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 67 ∨ ¬ v 88 ∨ ¬ v 75 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42)
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : v 19 := u11x6 (d18536 v h) (neg2 b79) b196 b124 (neg2 b158) (neg2 b88) (neg2 b73) b43 b27 b81 b18
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  exact u5x5 h.g12.c1403 b18 (neg2 b73) b22 (neg2 b75) b72

theorem d19220 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 42 ∨ ¬ v 35 ∨ v 45 ∨ v 196 ∨ v 124 ∨ v 27 ∨ ¬ v 88 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 226 ∨ v 190 ∨ v 118 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : v 81 := u23x2 (d19217 v h) b43 b42 b45 b196 b124 b27 (neg2 b88) b228 b192 b120 (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b158) b226 b190 b118 b76 (neg2 b26) (neg2 b3) b74 b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19221 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 196 ∨ v 160 ∨ v 124 ∨ ¬ v 67 ∨ ¬ v 9 ∨ ¬ v 75 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b35 : v 35 := u19x0 (d19218 v h) b45 b196 b160 b124 (neg2 b67) (neg2 b9) (neg2 b75) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b34) b2 b76 (neg2 b26) (neg2 b3) b74 b18
  have b42 : ¬ v 42 := u16x0 (d19219 v h) (neg2 b35) b196 b124 (neg2 b73) b27 (neg2 b5) (neg2 b67) (neg2 b88) (neg2 b75) (neg2 b79) (neg2 b41) (neg2 b34) b2 (neg2 b3) b18
  have b43 : v 43 := u24x0 (d19220 v h) b42 (neg2 b35) b45 b196 b124 b27 (neg2 b88) b228 b192 b120 (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b34) (neg2 b158) b226 b190 b118 b76 (neg2 b26) (neg2 b3) b74 b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g18.c2247 b42 b45 b46 b47 (neg2 b88)

theorem d19222 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 75 ∨ v 207 ∨ v 243 ∨ ¬ v 41 ∨ v 274 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d19223 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 9 ∨ ¬ v 75 ∨ ¬ v 84 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 2 ∨ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b45 : ¬ v 45 := u9x0 (d19222 v h) (neg2 b75) b207 b243 (neg2 b41) b274 (neg2 b17) (neg2 b3) (neg2 b70)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u18x18 (d19221 v h) b45 b196 b160 b124 (neg2 b67) (neg2 b9) (neg2 b75) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b34) b2 b76 (neg2 b26) (neg2 b3) b74 b18

theorem d19224 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b75 : v 75 := u9x0 (d19215 v h) (neg2 b78) b80 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b9 : v 9 := u9x3 (d19166 v h) b37 (neg2 b84) (neg2 b41) (neg2 b75) b189 (neg2 b17) (neg2 b3) (neg2 b70)
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : ¬ v 45 := u9x0 (d19222 v h) (neg2 b75) b207 b243 (neg2 b41) b274 (neg2 b17) (neg2 b3) (neg2 b70)
  have b67 : ¬ v 67 := u15x0 (d19223 v h) (neg2 b9) (neg2 b75) (neg2 b84) (neg2 b78) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b34) b2 b76 (neg2 b26) (neg2 b3) b74 b18
  have b33 : v 33 := u8x4 (d12581 v h) b68 (neg2 b34) (neg2 b26) (neg2 b78) b67 b66 b25
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19225 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 41 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u8x2 (d12602 v h) (neg2 b17) (neg2 b41) b80 (neg2 b3) (neg2 b70) b78 b77
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d19226 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u8x0 (d19224 v h) b80 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  exact u7x7 (d19225 v h) b78 b80 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)

theorem d19227 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 8 ∨ v 75 ∨ ¬ v 115 ∨ ¬ v 41 ∨ v 37 ∨ ¬ v 34 ∨ v 66 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b9 : v 9 := u5x0 h.g40.c5170 b37 b45 b189 b225
  have b43 : v 43 := u5x0 h.g18.c2303 b45 b74 b75 b76
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b68 : v 68 := u7x4 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b66 b25
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b11 : v 11 := u4x3 (d7917 v h) b79 b7 (neg2 b68)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g19.c2404 b44 b45 b46 b79 b48

theorem d19228 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 115 ∨ ¬ v 41 ∨ v 37 ∨ ¬ v 34 ∨ v 66 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b45 : v 45 := u14x0 (d19227 v h) (neg2 b8) b75 (neg2 b115) (neg2 b41) b37 (neg2 b34) b66 b76 b189 (neg2 b26) (neg2 b3) b25 b74
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  exact u5x5 h.g38.c4926 b7 b36 b44 b189 b225

theorem d19229 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b75 : v 75 := u13x0 (d19228 v h) (neg2 b115) (neg2 b41) b37 (neg2 b34) b66 b76 b189 (neg2 b26) (neg2 b3) b25 (neg2 b70) b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : v 33 := u5x0 h.g15.c1819 b37 b66 (neg2 b83) b68
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d19230 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 75 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b80 : v 80 := u7x0 (d19226 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u7x0 (d19229 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b43 : ¬ v 43 := u14x0 (d19212 v h) (neg2 b9) b193 b229 (neg2 b67) b75 (neg2 b41) (neg2 b29) b2 b76 (neg2 b26) (neg2 b3) (neg2 b70) b74
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b85 : ¬ v 85 := u5x1 h.g18.c2276 b43 b74 b75 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b47 : v 47 := u5x3 h.g18.c2337 b44 b77 b78 (neg2 b88)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b31 : ¬ v 31 := u4x1 h.g6.c556 (neg2 b29) (neg2 b45) (neg2 b47)
  exact u21x21 (d18575 v h) b31 (neg2 b88) (neg2 b35) b37 b10 b85 b77 (neg2 b5) b178 (neg2 b73) (neg2 b34) b2 b4 (neg2 b26) b19 (neg2 b6) b43 b27 (neg2 b70) b33 b18

theorem d19231 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 234 ∨ v 126 ∨ v 198 ∨ v 233 ∨ v 197 ∨ v 125 ∨ ¬ v 73 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 158 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b6 : ¬ v 6 := u4x1 h.g3.c282 (neg2 b3) (neg2 b41) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  exact u12x12 (d18856 v h) b6 b126 b235 b81 b198 b19 (neg2 b73) b125 b197 (neg2 b158) (neg2 b70) b18

theorem d19232 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b80 : v 80 := u7x0 (d19226 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u7x0 (d19229 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b42 : ¬ v 42 := u7x0 (d19198 v h) (neg2 b35) b75 (neg2 b34) b76 (neg2 b26) b74
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b67 : ¬ v 67 := u8x0 (d19230 v h) b75 (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b43 : ¬ v 43 := u14x0 (d19231 v h) b234 b126 b198 b233 b197 b125 (neg2 b73) (neg2 b35) (neg2 b41) (neg2 b158) (neg2 b3) (neg2 b70) b18
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b6 : v 6 := u5x0 h.g11.c1174 b10 (neg2 b70) b75 b76
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d19234 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 88 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 75 ∨ v 151 ∨ ¬ v 79 ∨ v 152 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 226 ∨ v 190 ∨ v 118 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d19235 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b41 : v 41 := u7x0 (d19211 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b80 : v 80 := u7x0 (d19226 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u7x0 (d19229 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b75 : v 75 := u7x0 (d19232 v h) (neg2 b29) b189 (neg2 b26) b25 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b33 : ¬ v 33 := u22x0 (d19234 v h) (neg2 b88) b228 b192 b120 (neg2 b75) b151 (neg2 b79) b152 (neg2 b80) (neg2 b41) (neg2 b29) (neg2 b34) b226 b190 b118 b189 (neg2 b26) (neg2 b17) (neg2 b3) b101 b74
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b39 : v 39 := u5x3 h.g15.c1831 b33 b37 (neg2 b82) b68
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b7 : v 7 := u3x2 h.g22.c3177 (neg2 b111) (neg2 b67)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b163 : v 163 := u14x2 (d19210 v h) (neg2 b7) (neg2 b20) (neg2 b5) (neg2 b73) b234 b198 b233 b197 (neg2 b9) b37 (neg2 b29) (neg2 b26) b101
  have b47 : v 47 := u5x3 h.g18.c2337 b44 b77 b78 (neg2 b88)
  have b160 : v 160 := u6x5 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162
  have b42 : ¬ v 42 := u4x2 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b47)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d19236 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ v 29 ∨ ¬ v 34 ∨ v 66 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b27 : v 27 := u5x0 h.g15.c1737 b29 b74 (neg2 b79) b76
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b68 : v 68 := u5x4 h.g13.c1575 b25 b29 b66 (neg2 b79)
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  exact u7x7 (d18887 v h) (neg2 b27) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25

theorem d19237 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 13 ∨ v 27 ∨ ¬ v 88 ∨ ¬ v 5 ∨ ¬ v 80 ∨ v 41 ∨ v 29 ∨ v 274 ∨ v 66 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u6x4 (d12995 v h) b25 b110 b29 (neg2 b80) b66
  have b44 : v 44 := u3x2 h.g23.c3189 (neg2 b112) (neg2 b88)
  have b31 : v 31 := u5x3 h.g13.c1579 b25 b29 b66 (neg2 b80)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b87 : ¬ v 87 := u5x3 h.g17.c2145 b41 b45 b66 (neg2 b88)
  have b47 : v 47 := u5x3 h.g17.c2148 b41 b45 b66 (neg2 b88)
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b28 : ¬ v 28 := u4x0 h.g6.c553 (neg2 b31) (neg2 b44) (neg2 b47)
  have b7 : ¬ v 7 := u4x0 h.g1.c133 (neg2 b13) (neg2 b44) (neg2 b47)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b199 : ¬ v 199 := u8x0 (d19193 v h) b27 b370 b132 b43 b28 (neg2 b80) b369
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u6x6 (d17081 v h) (neg2 b244) b29 b371 b369 (neg2 b80) b370

theorem d19238 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 125 ∨ v 43 ∨ v 42 ∨ v 81 ∨ v 126 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 266 ∨ v 122 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19239 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 163 ∨ ¬ v 73 ∨ v 43 ∨ ¬ v 7 ∨ v 42 ∨ v 234 ∨ v 126 ∨ ¬ v 13 ∨ v 27 ∨ ¬ v 107 ∨ v 39 ∨ ¬ v 5 ∨ v 78 ∨ v 79 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 266 ∨ v 122 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b6 : v 6 := u13x0 (d19238 v h) b125 b43 b42 b81 b126 b376 b348 b320 b85 b266 b122 (neg2 b70)
  have b95 : ¬ v 95 := u6x0 (d16830 v h) (neg2 b6) b79 b77 (neg2 b5) b78
  have b59 : ¬ v 59 := u6x3 (d14898 v h) b79 b78 (neg2 b6) b77 (neg2 b5)
  have b19 : ¬ v 19 := u7x3 (d12463 v h) b79 (neg2 b6) (neg2 b70) (neg2 b5) b78 b77
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b199 : ¬ v 199 := u5x3 h.g38.c4849 b27 b35 b43 b59
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b20 : v 20 := u8x2 (d15433 v h) b77 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x0 h.g43.c5964 b39 b163 b199 b235
  exact u4x4 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20) (neg2 b23)

theorem d19240 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ v 266 ∨ v 2 ∨ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b80 : v 80 := u13x0 (d19236 v h) b41 b29 (neg2 b34) b66 b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : ¬ v 79 := u5x3 h.g13.c1576 b25 b29 b66 (neg2 b80)
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b31 : v 31 := u5x3 h.g13.c1579 b25 b29 b66 (neg2 b80)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b157 : v 157 := u5x4 (d19061 v h) (neg2 b67) b116 b2 b41
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b112 : v 112 := u6x4 (d12995 v h) b25 b110 b29 (neg2 b80) b66
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b44 : v 44 := u3x2 h.g23.c3189 (neg2 b112) (neg2 b88)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b37 : v 37 := u5x1 h.g15.c1831 b33 (neg2 b82) b39 b68
  have b45 : v 45 := u11x0 (d19237 v h) (neg2 b13) b27 (neg2 b88) (neg2 b5) (neg2 b80) b41 b29 b274 b66 b25
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b35 : v 35 := u25x0 (d19239 v h) b163 (neg2 b73) b43 (neg2 b7) b42 b234 b126 (neg2 b13) b27 (neg2 b107) b39 (neg2 b5) b78 b79 b376 b348 b320 b85 b266 b122 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b6 : ¬ v 6 := u7x3 (d12455 v h) (neg2 b35) b79 b77 (neg2 b70) (neg2 b5) b78
  have b4 : v 4 := u12x5 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b190 b226 b6 b43 (neg2 b70) b118
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  exact u5x5 h.g11.c1171 b6 b10 b74 b14 b76

theorem d19241 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u6x0 (d19129 v h) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u6x0 (d19186 v h) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b29 : ¬ v 29 := u6x0 (d19235 v h) b189 (neg2 b26) b25 b74 b18
  have b41 : v 41 := u12x0 (d19240 v h) b29 b266 b2 b76 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b79 : v 79 := u7x0 (d19185 v h) (neg2 b41) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b80 : ¬ v 80 := u5x4 h.g13.c1576 b25 b29 b66 (neg2 b79)
  exact u7x7 (d19225 v h) b78 b80 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)

theorem d19242 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 233 ∨ ¬ v 76 ∨ ¬ v 49 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g5.c450 (neg2 b17) (neg2 b49) (neg2 b51)
  have b235 : v 235 := u5x4 h.g35.c4507 b18 b34 b163 b50
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  exact u5x5 (d17276 v h) b19 (neg2 b73) (neg2 b235) b233 b234

theorem d19243 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 53 ∨ v 10 ∨ v 21 ∨ ¬ v 76 ∨ ¬ v 92 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u5x3 h.g19.c2632 b51 b53 b74 (neg2 b92)
  have b75 : v 75 := u5x3 h.g19.c2629 b51 b53 b74 (neg2 b92)
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19244 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 76 ∨ ¬ v 49 ∨ ¬ v 78 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g5.c450 (neg2 b17) (neg2 b49) (neg2 b51)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b5 : v 5 := u7x1 (d17516 v h) b19 b160 b124 b196 b106 (neg2 b76)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b163 : ¬ v 163 := u7x1 (d19070 v h) (neg2 b78) b161 b27 b115 b41 b25
  exact u11x11 (d19242 v h) (neg2 b51) b163 (neg2 b5) (neg2 b73) b233 (neg2 b76) (neg2 b49) b34 (neg2 b2) (neg2 b17) b18

theorem d19245 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 51 ∨ ¬ v 76 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  exact u8x8 (d19243 v h) b51 b53 b10 b21 (neg2 b76) (neg2 b92) (neg2 b70) b74

theorem d19246 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 50 ∨ v 234 ∨ ¬ v 78 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b163 : ¬ v 163 := u7x1 (d19070 v h) (neg2 b78) b161 b27 b115 b41 b25
  have b58 : v 58 := u5x4 h.g35.c4509 b18 b34 b163 b50
  have b235 : v 235 := u5x4 h.g35.c4507 b18 b34 b163 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b93 : v 93 := u4x0 (d17273 v h) (neg2 b235) b233 b234
  exact u4x4 (d17355 v h) b106 b107 b59 (neg2 b93)

theorem d19247 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 78 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b51 : ¬ v 51 := u13x0 (d19244 v h) (neg2 b76) (neg2 b49) (neg2 b78) b34 (neg2 b2) (neg2 b79) b41 (neg2 b26) (neg2 b3) b25 b106 b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b37 : ¬ v 37 := u10x0 (d19245 v h) b51 (neg2 b76) (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b27 : v 27 := u11x0 (d19246 v h) b50 b234 (neg2 b78) b34 (neg2 b2) (neg2 b79) b41 b25 b106 b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u5x1 h.g36.c4670 b5 b153 b51 b225
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  exact u7x7 (d17516 v h) b19 b5 b160 b124 b196 b106 (neg2 b76)

theorem d19248 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 75 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ v 171 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4044 (neg2 b92) b53
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d19249 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b76 : ¬ v 76 := u11x0 (d19247 v h) (neg2 b78) b34 (neg2 b2) (neg2 b79) b41 (neg2 b29) (neg2 b26) b25 b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b37 : ¬ v 37 := u10x0 (d19248 v h) (neg2 b75) (neg2 b49) (neg2 b33) (neg2 b92) b171 b275 (neg2 b17) (neg2 b3) (neg2 b70)
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19250 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 116 ∨ v 187 ∨ ¬ v 79 ∨ ¬ v 240 ∨ v 41 ∨ ¬ v 29 ∨ v 343 ∨ ¬ v 189 ∨ v 341 := by
  apply Classical.byContradiction
  intro rejected
  have b188 : ¬ v 188 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b66 : ¬ v 66 := u4x0 (d17218 v h) b188 b187 (neg2 b189)
  have b86 : ¬ v 86 := u5x1 (d17220 v h) b41 b188 b187 (neg2 b189)
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  exact u6x6 (d17029 v h) (neg2 b240) b28 (neg2 b79) b341 b342 b343

theorem d19252 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b78 : ¬ v 78 := u10x0 (d19249 v h) b34 (neg2 b2) (neg2 b79) b41 (neg2 b29) (neg2 b26) b25 b74 b18
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b188 : v 188 := u10x0 (d19250 v h) (neg2 b116) b187 (neg2 b79) (neg2 b240) b41 (neg2 b29) b343 (neg2 b189) b341
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b8 : ¬ v 8 := u7x4 (d15564 v h) (neg2 b49) b77 b78 b80 (neg2 b3) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b20 : ¬ v 20 := u8x3 (d15510 v h) (neg2 b49) (neg2 b14) b77 b80 b78 (neg2 b3) (neg2 b17)
  exact u5x5 h.g13.c1470 b20 (neg2 b73) b78 b23 (neg2 b76)

theorem d19253 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 84 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d19254 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 76 ∨ v 37 ∨ ¬ v 34 ∨ v 9 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b75 : v 75 := u6x0 (d19253 v h) (neg2 b84) b37 (neg2 b34) (neg2 b2) b74
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19255 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 380 ∨ v 15 ∨ v 116 ∨ ¬ v 34 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b379 : ¬ v 379 := u2x0 h.g55.c7407 b148
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b188 : v 188 := u6x1 (d17594 v h) b25 b116 b33 (neg2 b189) (neg2 b79)
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b88 : ¬ v 88 := u3x1 h.g28.c3687 (neg2 b188) b41
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b330 : v 330 := u5x3 (d17007 v h) (neg2 b256) b15 (neg2 b67) b331
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  exact u2x2 h.g50.c7001 (neg2 b330) b180

theorem d19256 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b84 : ¬ v 84 := u6x1 (d19253 v h) b75 b37 (neg2 b34) (neg2 b2) b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b15 : ¬ v 15 := u4x1 h.g1.c97 (neg2 b2) (neg2 b34) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b33 : v 33 := u10x0 (d19255 v h) b380 b15 b116 (neg2 b34) (neg2 b79) b41 (neg2 b189) (neg2 b26) b25
  have b16 : ¬ v 16 := u4x1 h.g3.c259 (neg2 b3) (neg2 b33) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d19257 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : v 34 := u9x0 (d19252 v h) (neg2 b2) b80 b41 (neg2 b29) (neg2 b26) b25 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b75 : v 75 := u12x0 (d19256 v h) b37 (neg2 b34) (neg2 b2) (neg2 b79) b41 (neg2 b189) (neg2 b26) (neg2 b3) b25 (neg2 b70) b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b78 : v 78 := u8x0 (d19159 v h) b80 b41 (neg2 b75) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b76 : ¬ v 76 := u14x1 (d19254 v h) (neg2 b78) b37 (neg2 b34) b9 (neg2 b2) (neg2 b79) b41 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b73 : v 73 := u6x2 (d14817 v h) b76 (neg2 b57) (neg2 b3) b74 (neg2 b33)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b121 : ¬ v 121 := u3x0 h.g23.c3256 (neg2 b92) b50
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d19258 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 2 ∨ v 187 ∨ v 115 ∨ ¬ v 79 ∨ ¬ v 57 ∨ ¬ v 240 ∨ v 41 ∨ ¬ v 29 ∨ v 343 ∨ ¬ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 341 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : v 188 := u10x0 (d19250 v h) (neg2 b116) b187 (neg2 b79) (neg2 b240) b41 (neg2 b29) b343 (neg2 b189) b341
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b243 : ¬ v 243 := u3x0 h.g32.c4044 (neg2 b92) b53
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b58 : ¬ v 58 := u4x3 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b57)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : v 242 := u4x3 (d17288 v h) b94 (neg2 b244) b243
  exact u2x2 h.g32.c4029 (neg2 b242) b95

theorem d19259 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 158 ∨ ¬ v 244 ∨ v 187 ∨ v 115 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : v 242 := u4x3 (d17288 v h) b94 (neg2 b244) b243
  exact u2x2 h.g32.c4029 (neg2 b242) b95

theorem d19260 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b2 : ¬ v 2 := u8x0 (d19257 v h) b80 b41 (neg2 b29) (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u15x0 (d19258 v h) b2 b187 b115 (neg2 b79) (neg2 b57) (neg2 b240) b41 (neg2 b29) b343 (neg2 b189) (neg2 b26) (neg2 b3) b341 b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b78 : ¬ v 78 := u12x0 (d19259 v h) b37 (neg2 b34) (neg2 b158) (neg2 b244) b187 b115 b41 (neg2 b189) (neg2 b3) b25 b101
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b76 : v 76 := u10x4 (d19202 v h) b80 b78 b41 b37 (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b67 : ¬ v 67 := u10x0 (d19087 v h) (neg2 b34) b2 (neg2 b79) b41 b157 (neg2 b26) (neg2 b3) b25 b101
  have b156 : v 156 := u11x0 (d19062 v h) (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 b157 (neg2 b26) (neg2 b3) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b68 : v 68 := u17x0 (d19089 v h) (neg2 b44) b78 (neg2 b73) (neg2 b156) (neg2 b29) b67 (neg2 b34) b66 b122 b41 (neg2 b76) (neg2 b26) (neg2 b3) b25 (neg2 b70) b18
  have b45 : v 45 := u5x1 (d17045 v h) (neg2 b244) (neg2 b87) b348 b349
  have b9 : v 9 := u5x1 (d17059 v h) (neg2 b244) (neg2 b68) b359 b358
  exact u4x4 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44) (neg2 b45)

theorem d19261 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 242 ∨ v 10 ∨ v 21 ∨ v 170 ∨ v 275 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b171 : ¬ v 171 := u3x0 h.g27.c3576 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d19262 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 37 ∨ v 170 ∨ ¬ v 115 ∨ ¬ v 57 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b242 : ¬ v 242 := u3x0 h.g32.c4036 (neg2 b91) b53
  have b76 : ¬ v 76 := u7x0 (d19261 v h) b242 b10 b21 b170 b275 (neg2 b70)
  have b51 : v 51 := u5x0 h.g19.c2631 b53 b74 (neg2 b91) b76
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b59 : ¬ v 59 := u4x3 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b57)
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2959 b59 b61 b74 b76
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d19263 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 115 ∨ v 188 ∨ ¬ v 80 ∨ ¬ v 240 ∨ v 41 ∨ ¬ v 29 ∨ v 371 ∨ ¬ v 189 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : ¬ v 187 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b66 : ¬ v 66 := u4x0 (d17218 v h) b188 b187 (neg2 b189)
  have b86 : ¬ v 86 := u5x1 (d17220 v h) b41 b188 b187 (neg2 b189)
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  exact u6x6 (d17079 v h) (neg2 b240) b28 b371 b369 (neg2 b80) b370

theorem d19264 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 49 ∨ v 37 ∨ ¬ v 33 ∨ v 170 ∨ ¬ v 83 ∨ ¬ v 57 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b61 : ¬ v 61 := u4x3 h.g9.c760 (neg2 b49) (neg2 b53) (neg2 b57)
  have b76 : ¬ v 76 := u7x0 (d19261 v h) b242 b10 b21 b170 b275 (neg2 b70)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2959 b59 b61 b74 b76
  exact u4x4 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57) (neg2 b63)

theorem d19265 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 53 ∨ v 37 ∨ ¬ v 80 ∨ ¬ v 44 ∨ ¬ v 240 ∨ ¬ v 29 ∨ v 371 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b153 : v 153 := u5x2 h.g40.c5158 b9 b37 b53 b225
  have b45 : v 45 := u5x2 h.g40.c5176 b9 b37 b53 b225
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  exact u6x6 (d17079 v h) (neg2 b240) b28 b371 b369 (neg2 b80) b370

theorem d19266 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 80 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b187 : v 187 := u10x0 (d19263 v h) (neg2 b115) b188 (neg2 b80) (neg2 b240) b41 (neg2 b29) b371 (neg2 b189) b369
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b37 : ¬ v 37 := u10x1 (d19262 v h) (neg2 b187) b170 (neg2 b115) (neg2 b57) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b53 : ¬ v 53 := u12x0 (d19264 v h) (neg2 b49) b37 (neg2 b33) b170 (neg2 b83) (neg2 b57) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b9 : v 9 := u9x0 (d19265 v h) b53 b37 (neg2 b80) (neg2 b44) (neg2 b240) (neg2 b29) b371 b25
  have b2 : ¬ v 2 := u4x0 h.g0.c66 (neg2 b9) (neg2 b26) (neg2 b29)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b86 : ¬ v 86 := u5x2 (d16997 v h) (neg2 b244) b45 b320 b321
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d19267 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 86 ∨ v 66 ∨ ¬ v 80 ∨ ¬ v 44 ∨ ¬ v 240 ∨ v 41 ∨ ¬ v 29 ∨ v 371 ∨ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b187 : v 187 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b87 : ¬ v 87 := u3x1 h.g28.c3679 (neg2 b187) b41
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  exact u6x6 (d17079 v h) (neg2 b240) b28 b371 b369 (neg2 b80) b370

theorem d19268 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b80 : v 80 := u7x0 (d19260 v h) b41 (neg2 b29) (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u11x0 (d19266 v h) (neg2 b80) b41 (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b187 : ¬ v 187 := u10x0 (d19267 v h) b86 b66 (neg2 b80) (neg2 b44) (neg2 b240) b41 (neg2 b29) b371 b369
  have b33 : v 33 := u6x4 (d17590 v h) (neg2 b80) b187 b115 b25 (neg2 b189)
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d19269 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 41 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x3 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b171 : ¬ v 171 := u3x0 h.g27.c3579 (neg2 b92) b53
  have b75 : ¬ v 75 := u10x1 (d19248 v h) (neg2 b37) (neg2 b49) (neg2 b33) (neg2 b92) b171 b275 (neg2 b17) (neg2 b3) (neg2 b70)
  have b51 : v 51 := u5x0 h.g19.c2629 b53 b74 b75 (neg2 b92)
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b43 : ¬ v 43 := u4x1 h.g8.c702 (neg2 b41) (neg2 b49) (neg2 b51)
  have b16 : v 16 := u5x4 h.g11.c1176 b6 b10 (neg2 b70) b75
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  exact u4x4 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41) (neg2 b48)

theorem d19270 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 76 ∨ ¬ v 2 ∨ v 34 ∨ v 37 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b53 : v 53 := u5x1 h.g19.c2629 b51 b74 b75 (neg2 b92)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b163 : ¬ v 163 := u7x2 (d18632 v h) (neg2 b79) b162 b160 b43 b27 b106
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g35.c4507 b18 b34 b163 b50 b235

theorem d19271 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 75 ∨ v 9 ∨ v 207 ∨ v 243 ∨ v 37 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b45 : v 45 := u5x2 h.g40.c5176 b9 b37 b53 b225
  have b153 : v 153 := u5x2 h.g40.c5158 b9 b37 b53 b225
  have b274 : v 274 := u9x5 (d19222 v h) (neg2 b45) (neg2 b75) b207 b243 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  exact u2x2 (d12943 v h) (neg2 b274) (neg2 b153)

theorem d19272 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 2 ∨ v 34 ∨ v 37 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u16x0 (d19270 v h) (neg2 b76) (neg2 b2) b34 b37 (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b26) (neg2 b3) b74 b18
  have b53 : v 53 := u10x0 (d19271 v h) (neg2 b75) b9 b207 b243 b37 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19273 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ v 37 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b76 : ¬ v 76 := u15x0 (d19272 v h) (neg2 b2) b34 b37 (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b26) (neg2 b3) b74 b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b53 : v 53 := u10x0 (d19271 v h) (neg2 b75) b9 b207 b243 b37 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b208 : ¬ v 208 := u5x3 h.g40.c5173 b9 b37 b45 b225
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19274 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 275 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b37 : ¬ v 37 := u10x0 (d19269 v h) (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b41) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b2 : ¬ v 2 := u14x0 (d19273 v h) b34 b37 (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) (neg2 b26) (neg2 b3) b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d19275 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 37 ∨ ¬ v 49 ∨ ¬ v 84 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u6x0 (d19253 v h) (neg2 b84) b37 (neg2 b34) (neg2 b2) b74
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b53 : v 53 := u10x0 (d19271 v h) (neg2 b75) b9 b207 b243 b37 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b45 : ¬ v 45 := u4x1 h.g8.c704 (neg2 b41) (neg2 b49) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b208 : ¬ v 208 := u5x3 h.g40.c5173 b9 b37 b45 b225
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19276 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d19268 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b78 : v 78 := u7x0 (d19225 v h) b80 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b37 : ¬ v 37 := u10x0 (d19269 v h) (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b41) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b34 : v 34 := u13x0 (d19274 v h) (neg2 b49) (neg2 b33) (neg2 b92) (neg2 b84) (neg2 b79) (neg2 b41) (neg2 b29) b275 (neg2 b26) (neg2 b3) b74 b18
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b2 : ¬ v 2 := u12x0 (d19275 v h) (neg2 b34) b37 (neg2 b49) (neg2 b84) (neg2 b41) (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  exact u5x5 h.g37.c4715 b6 b122 b43 b51 b230

theorem d19277 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 116 ∨ v 188 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b45 : ¬ v 45 := u4x3 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b170 : ¬ v 170 := u3x0 h.g27.c3571 (neg2 b91) b53
  have b242 : ¬ v 242 := u3x0 h.g32.c4036 (neg2 b91) b53
  have b76 : ¬ v 76 := u7x0 (d19261 v h) b242 b10 b21 b170 b275 (neg2 b70)
  have b43 : ¬ v 43 := u8x0 (d18866 v h) (neg2 b41) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  have b51 : v 51 := u5x0 h.g19.c2631 b53 b74 (neg2 b91) b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  exact u5x5 h.g11.c1171 b6 b10 b74 b14 b76

theorem d19278 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 116 ∨ v 188 ∨ ¬ v 41 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b33 : v 33 := u6x3 (d17594 v h) b25 b188 b116 (neg2 b189) (neg2 b79)
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d19279 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b41 : v 41 := u6x0 (d19268 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b80 : v 80 := u6x0 (d19276 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u9x0 (d19278 v h) b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b167 : ¬ v 167 := u3x0 h.g26.c3551 (neg2 b76) b20
  have b86 : ¬ v 86 := u3x1 h.g22.c3173 (neg2 b110) b44
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b60 : v 60 := u5x4 h.g39.c5096 b20 b36 b44 b52
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b168 : ¬ v 168 := u6x2 (d17180 v h) b20 (neg2 b73) b167 b165 b166
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  exact u4x4 (d8025 v h) b168 b25 (neg2 b189) b57

theorem d19281 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 76 ∨ v 9 ∨ ¬ v 91 ∨ v 170 ∨ v 242 ∨ v 206 ∨ v 37 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b45 : v 45 := u5x2 h.g40.c5176 b9 b37 b53 b225
  have b134 : ¬ v 134 := u3x0 h.g24.c3339 (neg2 b91) b53
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19282 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 9 ∨ ¬ v 49 ∨ ¬ v 91 ∨ v 170 ∨ v 242 ∨ v 206 ∨ v 37 ∨ ¬ v 41 ∨ v 275 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b53 : v 53 := u12x0 (d19281 v h) (neg2 b76) b9 (neg2 b91) b170 b242 b206 b37 (neg2 b41) (neg2 b17) (neg2 b3) (neg2 b70)
  have b21 : ¬ v 21 := u4x1 h.g5.c452 (neg2 b17) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  exact u7x7 (d19261 v h) (neg2 b76) b242 b10 b21 b170 b275 (neg2 b70)

theorem d19283 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b41 : v 41 := u6x0 (d19268 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b80 : v 80 := u6x0 (d19276 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u9x0 (d19278 v h) b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b37 : ¬ v 37 := u12x0 (d19277 v h) b116 b188 (neg2 b41) (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b75 : v 75 := u7x0 (d19279 v h) (neg2 b2) (neg2 b29) (neg2 b26) b25 b74 b18
  have b76 : ¬ v 76 := u13x0 (d19282 v h) b9 (neg2 b49) (neg2 b91) b170 b242 b206 b37 (neg2 b41) b275 (neg2 b17) (neg2 b3) (neg2 b70)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b73 : v 73 := u8x6 (d17605 v h) b76 (neg2 b33) b74 b6 (neg2 b189) (neg2 b70) (neg2 b3)
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  exact u8x8 (d18923 v h) b72 (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b69 b18

theorem d19284 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b41 : v 41 := u6x0 (d19268 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b80 : v 80 := u6x0 (d19276 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u9x0 (d19278 v h) b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b156 : ¬ v 156 := u5x0 (d18978 v h) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b83)
  have b37 : ¬ v 37 := u12x0 (d19277 v h) b116 b188 (neg2 b41) (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b2 : ¬ v 2 := u7x0 (d19283 v h) b34 (neg2 b29) (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b43 : ¬ v 43 := u8x0 (d18866 v h) (neg2 b41) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d19285 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 196 ∨ v 160 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 91 ∨ ¬ v 78 ∨ ¬ v 83 ∨ v 37 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 275 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b84 : ¬ v 84 := u12x4 (d19275 v h) (neg2 b2) (neg2 b34) b37 (neg2 b49) (neg2 b41) (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b76 : ¬ v 76 := u13x0 (d19282 v h) b9 (neg2 b49) (neg2 b91) b170 b242 b206 b37 (neg2 b41) b275 (neg2 b17) (neg2 b3) (neg2 b70)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d19286 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : v 41 := u6x0 (d19268 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b80 : v 80 := u6x0 (d19276 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b37 : ¬ v 37 := u12x0 (d19277 v h) b116 b188 (neg2 b41) (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b115 : v 115 := u9x0 (d19278 v h) b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b78 : v 78 := u7x0 (d19171 v h) b79 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b156 : ¬ v 156 := u5x0 (d18978 v h) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b83)
  have b34 : v 34 := u6x0 (d19284 v h) (neg2 b29) (neg2 b26) b25 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b2 : ¬ v 2 := u19x0 (d19285 v h) b196 b160 (neg2 b34) (neg2 b49) (neg2 b33) (neg2 b91) (neg2 b78) (neg2 b83) b37 (neg2 b80) (neg2 b41) (neg2 b29) b275 (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b157 : v 157 := u6x3 (d18009 v h) b2 b156 b101 (neg2 b41) (neg2 b3)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b43 : ¬ v 43 := u8x0 (d18866 v h) (neg2 b41) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  exact u17x17 (d18868 v h) b27 (neg2 b41) (neg2 b29) b230 b122 (neg2 b91) (neg2 b115) (neg2 b80) (neg2 b26) (neg2 b17) (neg2 b5) (neg2 b33) b76 (neg2 b158) b25 b74 b18

theorem d19287 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 33 ∨ v 41 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  exact u4x4 (d17218 v h) (neg2 b66) b188 b187 (neg2 b189)

theorem d19288 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 82 ∨ v 41 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u9x0 (d19287 v h) b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  exact u4x4 (d17218 v h) (neg2 b66) b188 b187 (neg2 b189)

theorem d19289 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 10 ∨ v 21 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b76 : ¬ v 76 := u8x1 (d12992 v h) b10 b206 b170 b242 b134 b21 (neg2 b70)
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  exact u6x6 (d19137 v h) b75 (neg2 b2) b76 (neg2 b26) b74 b18

theorem d19290 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 2 ∨ ¬ v 37 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u9x0 (d19288 v h) b82 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b80 : v 80 := u9x0 (d19289 v h) b10 b21 (neg2 b2) b41 (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b187 : v 187 := u4x2 (d17218 v h) (neg2 b66) b188 (neg2 b189)
  exact u10x10 (d19262 v h) (neg2 b187) (neg2 b37) b170 (neg2 b115) (neg2 b57) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74

theorem d19291 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 115 ∨ v 33 ∨ v 41 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b116 : ¬ v 116 := u9x0 (d19287 v h) b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b68 : v 68 := u6x3 (d7588 v h) b25 b29 b80 b78 b66
  have b188 : v 188 := u6x1 (d17594 v h) b25 b116 b33 (neg2 b189) (neg2 b79)
  exact u2x2 (d16352 v h) (neg2 b68) (neg2 b188)

theorem d19292 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ v 33 ∨ v 41 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b116 : ¬ v 116 := u9x0 (d19287 v h) b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b80 : v 80 := u10x0 (d19291 v h) b115 b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b187 : v 187 := u6x1 (d17590 v h) (neg2 b80) b115 b25 b33 (neg2 b189)
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  exact u2x2 (d16348 v h) (neg2 b187) (neg2 b67)

theorem d19293 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 82 ∨ v 41 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b115 : v 115 := u9x0 (d19292 v h) b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b80 : v 80 := u7x0 (d19143 v h) b79 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b188 : v 188 := u5x2 (d17221 v h) b33 (neg2 b82) b187 (neg2 b189)
  exact u3x3 h.g28.c3685 (neg2 b188) (neg2 b80) b25

theorem d19294 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ ¬ v 80 ∨ ¬ v 33 ∨ v 29 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u5x3 h.g13.c1576 b25 b29 b66 (neg2 b80)
  have b112 : v 112 := u6x4 (d12995 v h) b25 b110 b29 (neg2 b80) b66
  have b75 : ¬ v 75 := u8x3 (d15611 v h) b77 (neg2 b70) (neg2 b17) b78 b79 (neg2 b33) (neg2 b3)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d19295 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 37 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : v 82 := u8x0 (d19290 v h) (neg2 b2) (neg2 b37) b41 (neg2 b26) b25 b74 b18
  have b33 : v 33 := u9x0 (d19293 v h) (neg2 b82) b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b80 : v 80 := u9x0 (d19289 v h) b10 b21 (neg2 b2) b41 (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : v 66 := u8x0 (d19294 v h) (neg2 b80) (neg2 b33) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b187 : v 187 := u4x2 (d17218 v h) (neg2 b66) b188 (neg2 b189)
  have b115 : v 115 := u3x2 (d16321 v h) (neg2 b66) b116
  have b87 : ¬ v 87 := u3x1 h.g28.c3679 (neg2 b187) b41
  have b170 : v 170 := u10x2 (d19262 v h) (neg2 b187) (neg2 b37) (neg2 b115) (neg2 b57) b275 (neg2 b17) (neg2 b3) (neg2 b70) b74
  exact u2x2 h.g26.c3565 (neg2 b170) b87

theorem d19296 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 41 ∨ ¬ v 70 ∨ v 29 ∨ ¬ v 189 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u9x1 (d19288 v h) b33 b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)
  exact u9x9 (d19293 v h) b33 (neg2 b82) b41 b29 (neg2 b189) (neg2 b17) (neg2 b3) b25 (neg2 b70)

theorem d19297 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u8x0 (d19296 v h) b41 (neg2 b70) b29 (neg2 b189) (neg2 b17) (neg2 b3) b25
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u7x0 (d19295 v h) (neg2 b37) b41 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b78 : ¬ v 78 := u8x2 (d18777 v h) b29 (neg2 b244) (neg2 b8) b315 b271 b261 b25
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  have b80 : ¬ v 80 := u8x1 (d19294 v h) b66 (neg2 b33) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b63 : v 63 := u5x3 h.g21.c3040 b60 b61 b78 b80
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  exact u4x4 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57) (neg2 b63)

theorem d19298 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 266 ∨ v 75 ∨ ¬ v 76 ∨ ¬ v 79 ∨ v 80 ∨ v 37 ∨ ¬ v 33 ∨ v 29 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b66 : v 66 := u6x5 (d7588 v h) b25 b29 b80 b68 b78
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b2 : v 2 := u2x0 (d12930 v h) (neg2 b66)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d19299 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b37 : ¬ v 37 := u6x0 (d19297 v h) b41 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u8x0 (d19296 v h) b41 (neg2 b70) b29 (neg2 b189) (neg2 b17) (neg2 b3) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x1 (d19143 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b76 : v 76 := u10x4 (d19202 v h) b80 b78 b41 b37 (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b75 : ¬ v 75 := u8x3 (d19159 v h) b78 b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b122 : ¬ v 122 := u7x1 (d19113 v h) b118 (neg2 b33) b120 b121 (neg2 b3) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b116 : ¬ v 116 := u15x0 (d19298 v h) b266 b75 (neg2 b76) (neg2 b79) b80 b37 (neg2 b33) b29 (neg2 b26) (neg2 b17) (neg2 b3) b25 (neg2 b70) b74
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b68 : v 68 := u6x3 (d7588 v h) b25 b29 b80 b78 b66
  have b32 : v 32 := u5x4 h.g13.c1577 b25 b29 b66 (neg2 b79)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b2 : ¬ v 2 := u12x3 (d19256 v h) b75 b37 (neg2 b34) (neg2 b79) b41 (neg2 b189) (neg2 b26) (neg2 b3) b25 (neg2 b70) b74
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b15 : v 15 := u4x1 (d14367 v h) (neg2 b189) b2 (neg2 b68)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b24 : ¬ v 24 := u4x3 h.g0.c55 (neg2 b11) (neg2 b15) (neg2 b22)
  have b254 : ¬ v 254 := u3x0 h.g33.c4109 (neg2 b82) b40
  have b256 : v 256 := u4x0 (d17055 v h) (neg2 b68) b359 b358
  exact u5x5 (d17315 v h) b24 (neg2 b73) (neg2 b256) b254 b255

theorem d19300 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u8x0 (d19296 v h) b41 (neg2 b70) b29 (neg2 b189) (neg2 b17) (neg2 b3) b25
  have b80 : v 80 := u6x0 (d19299 v h) b41 (neg2 b26) b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x0 (d19179 v h) (neg2 b80) b29 b25
  have b66 : v 66 := u8x0 (d19294 v h) (neg2 b80) (neg2 b33) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b187 : v 187 := u4x2 (d17218 v h) (neg2 b66) b188 (neg2 b189)
  have b79 : ¬ v 79 := u3x1 h.g28.c3677 (neg2 b187) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u8x3 (d15611 v h) b77 (neg2 b70) (neg2 b17) b78 b79 (neg2 b33) (neg2 b3)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d19301 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u5x0 (d19241 v h) (neg2 b26) b25 b74 b18
  have b29 : ¬ v 29 := u5x0 (d19286 v h) (neg2 b26) b25 b74 b18
  have b41 : v 41 := u5x0 (d19300 v h) (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19185 v h) (neg2 b41) b29 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b80 : v 80 := u7x1 (d19225 v h) b78 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  exact u9x9 (d19278 v h) b115 b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101

theorem d19302 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 116 ∨ v 156 ∨ v 80 ∨ v 189 ∨ v 41 ∨ v 78 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b7 : ¬ v 7 := u10x2 (d19017 v h) b154 b156 b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d19306 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 80 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u7x4 (d15564 v h) (neg2 b49) b77 b78 b80 (neg2 b3) (neg2 b17)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b20 : ¬ v 20 := u8x3 (d15510 v h) (neg2 b49) (neg2 b14) b77 b80 b78 (neg2 b3) (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d19307 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 57 ∨ v 80 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b63 : v 63 := u5x3 h.g21.c2986 b60 b77 b78 b80
  exact u4x4 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57) (neg2 b63)

theorem d19308 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b49 : ¬ v 49 := u7x0 (d19306 v h) b80 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b57 : v 57 := u4x1 (d8046 v h) b25 b41 b49
  have b8 : ¬ v 8 := u7x0 (d19307 v h) (neg2 b57) b80 b78 (neg2 b17) (neg2 b3) b77
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  exact u4x4 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57) (neg2 b60)

theorem d19309 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 57 ∨ v 79 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b64 : v 64 := u5x4 h.g21.c2982 b60 b77 b78 b79
  exact u4x4 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57) (neg2 b64)

theorem d19310 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 79 ∨ ¬ v 70 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u8x0 (d19309 v h) (neg2 b57) b79 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b8 : v 8 := u8x1 (d15433 v h) b77 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g5.c483 (neg2 b17) (neg2 b24) (neg2 b57)
  exact u5x5 h.g21.c2982 b60 b77 b78 b79 b64

theorem d19311 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 49 ∨ v 79 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b56 : v 56 := u5x4 h.g20.c2657 b52 b77 b78 b79
  exact u4x4 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49) (neg2 b56)

theorem d19312 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 79 ∨ ¬ v 70 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u8x0 (d19311 v h) (neg2 b49) b79 b78 (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b8 : v 8 := u8x1 (d15433 v h) b77 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  exact u5x5 h.g20.c2657 b52 b77 b78 b79 b56

theorem d19313 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  exact u7x7 (d19312 v h) (neg2 b49) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77

theorem d19314 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 10 ∨ v 153 ∨ ¬ v 4 ∨ v 189 ∨ ¬ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b6 : ¬ v 6 := u6x3 (d17395 v h) (neg2 b4) (neg2 b2) (neg2 b34) b153 b189
  have b16 : v 16 := u5x4 h.g11.c1182 b6 b10 (neg2 b70) b14
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19315 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 153 ∨ ¬ v 70 ∨ ¬ v 4 ∨ v 189 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b10 : v 10 := u7x1 (d19314 v h) (neg2 b2) b153 (neg2 b4) b189 (neg2 b34) (neg2 b70)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d19316 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 154 ∨ v 26 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  exact u6x6 (d19315 v h) (neg2 b2) b153 (neg2 b70) (neg2 b4) b189 (neg2 b34)

theorem d19317 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 27 ∨ v 73 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b76 : v 76 := u7x0 (d14814 v h) b6 b35 (neg2 b3) b74 (neg2 b33) b73
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d19318 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 29 ∨ v 41 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u4x0 (d19301 v h) b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b80 : v 80 := u7x0 (d19308 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u7x0 (d19313 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b33 : v 33 := u10x0 (d19316 v h) b189 (neg2 b2) (neg2 b34) (neg2 b79) (neg2 b80) b154 b26 b25 (neg2 b70)
  have b118 : v 118 := u7x0 (d19113 v h) (neg2 b122) (neg2 b33) b120 b121 (neg2 b3) b101
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b27 : v 27 := u5x0 h.g14.c1684 b73 b74 (neg2 b79) (neg2 b80)
  have b37 : ¬ v 37 := u10x0 (d19317 v h) (neg2 b27) b73 b6 (neg2 b33) (neg2 b29) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b76 : v 76 := u9x5 (d18751 v h) b73 (neg2 b34) b189 b153 b74 (neg2 b2) b18 b5
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b19 : v 19 := u7x0 (d17516 v h) b5 b160 b124 b196 b106 (neg2 b76)
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d19319 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 79 ∨ v 116 ∨ v 188 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b33 : v 33 := u6x3 (d17594 v h) b25 b188 b116 (neg2 b189) (neg2 b79)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d19320 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19301 v h) b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u7x0 (d19308 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u7x0 (d19313 v h) b41 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b189 : ¬ v 189 := u6x0 (d19319 v h) (neg2 b79) b116 b188 b25 b101
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  exact u6x6 (d19318 v h) b189 (neg2 b29) b41 b25 b74 b18

theorem d19321 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 30 ∨ ¬ v 27 ∨ v 153 ∨ ¬ v 29 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27) (neg2 b30)

theorem d19322 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 27 ∨ v 189 ∨ v 153 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b37 : ¬ v 37 := u6x0 (d19321 v h) (neg2 b30) (neg2 b27) b153 (neg2 b29) b189
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b5 : ¬ v 5 := u4x0 h.g0.c71 (neg2 b9) (neg2 b27) (neg2 b29)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d19323 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u4x0 (d19301 v h) b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : v 41 := u4x0 (d19320 v h) b25 b74 b18
  have b80 : v 80 := u7x1 (d19225 v h) b78 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b189 : ¬ v 189 := u9x4 (d19278 v h) b115 b116 b188 (neg2 b41) (neg2 b17) (neg2 b3) b25 b101
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b154 : v 154 := u10x6 (d19316 v h) b33 b189 (neg2 b2) (neg2 b34) (neg2 b79) (neg2 b80) b26 b25 (neg2 b70)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b4 : ¬ v 4 := u6x3 (d19315 v h) (neg2 b2) b153 (neg2 b70) b189 (neg2 b34)
  have b27 : v 27 := u5x0 h.g14.c1684 b73 b74 (neg2 b79) (neg2 b80)
  have b69 : ¬ v 69 := u7x1 (d16747 v h) b4 b26 (neg2 b80) (neg2 b79) (neg2 b70) b118
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  exact u5x5 (d19322 v h) (neg2 b30) (neg2 b27) b189 b153 (neg2 b29)

theorem d19324 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 4 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  exact u7x7 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154

theorem d19325 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr z))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u4x0 (d19301 v h) b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b41 : v 41 := u4x0 (d19320 v h) b25 b74 b18
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b80 : v 80 := u7x1 (d19225 v h) b78 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b189 : ¬ v 189 := u9x4 (d19278 v h) b115 b116 b188 (neg2 b41) (neg2 b17) (neg2 b3) b25 b101
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b33 : v 33 := u4x0 (d19323 v h) b25 b74 b18
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b6 : ¬ v 6 := u6x0 (d17513 v h) (neg2 b33) b153 b189 (neg2 b70) (neg2 b3)
  have b73 : ¬ v 73 := u7x0 (d19324 v h) b4 (neg2 b80) (neg2 b79) b26 (neg2 b70) b18
  have b27 : v 27 := u5x0 h.g14.c1684 b73 b74 (neg2 b79) (neg2 b80)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b69 : v 69 := u5x1 h.g14.c1618 b26 b30 b71 (neg2 b80)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  exact u7x7 (d16747 v h) b4 (neg2 b69) b26 (neg2 b80) (neg2 b79) (neg2 b70) b118

theorem d19326 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 243 ∨ v 207 ∨ v 75 ∨ ¬ v 87 ∨ v 254 ∨ v 182 ∨ v 218 ∨ ¬ v 2 ∨ v 68 ∨ ¬ v 29 ∨ v 41 ∨ ¬ v 26 ∨ v 282 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b67 : v 67 := u10x6 (d18987 v h) b45 b243 b207 b41 (neg2 b87) (neg2 b73) b68 b9 b282
  exact u5x5 (d11798 v h) (neg2 b67) b182 b254 b218 b15

theorem d19327 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 254 ∨ v 182 ∨ v 218 ∨ v 193 ∨ v 229 ∨ ¬ v 2 ∨ ¬ v 116 ∨ v 21 ∨ ¬ v 29 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b42 : ¬ v 42 := u15x0 (d19326 v h) b243 b207 b75 (neg2 b87) b254 b182 b218 (neg2 b2) b68 (neg2 b29) b41 (neg2 b26) b282 b74
  have b4 : v 4 := u10x3 (d18993 v h) b42 (neg2 b87) b41 b190 b226 b193 b229 b3 (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b16 : v 16 := u5x4 h.g11.c1176 b6 b10 (neg2 b70) b75
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  exact u4x4 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4) (neg2 b16)

theorem d19328 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 116 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b77 : v 77 := u17x0 (d19327 v h) b254 b182 b218 b193 b229 (neg2 b2) (neg2 b116) b21 (neg2 b29) b80 b79 b41 (neg2 b26) b3 b74 b18
  have b27 : v 27 := u5x0 h.g15.c1715 (neg2 b77) b74 b31 b32
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d19329 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 2 ∨ v 37 ∨ v 157 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 189 ∨ v 154 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b14 : ¬ v 14 := u9x5 (d18074 v h) b2 b157 b153 (neg2 b70) (neg2 b39) b156 b154 b189
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d19330 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b34 : v 34 := u13x0 (d19328 v h) (neg2 b116) b21 (neg2 b29) (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b2 : ¬ v 2 := u7x6 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b26)
  have b33 : v 33 := u12x0 (d19329 v h) b2 b37 b157 b68 (neg2 b84) (neg2 b29) b189 b154 (neg2 b26) b3 (neg2 b70)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d19332 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 76 ∨ ¬ v 37 ∨ v 31 ∨ ¬ v 83 ∨ ¬ v 29 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : v 27 := u5x0 h.g14.c1686 b73 b74 b31 b76
  have b35 : v 35 := u5x0 h.g16.c1927 b73 b74 (neg2 b83) b76
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d19333 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 37 ∨ v 31 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 83 ∨ v 21 ∨ ¬ v 29 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b73 : v 73 := u7x0 (d19332 v h) b76 (neg2 b37) b31 (neg2 b83) (neg2 b29) b74
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b283 : v 283 := u6x4 (d16928 v h) (neg2 b230) b18 (neg2 b73) b282 b281
  have b339 : v 339 := u6x4 (d17026 v h) (neg2 b230) b18 b337 b338 (neg2 b75)
  have b208 : v 208 := u2x1 h.g46.c6611 (neg2 b283)
  exact u3x3 h.g51.c7080 (neg2 b339) (neg2 b208) b21

theorem d19334 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 115 ∨ v 21 ∨ ¬ v 29 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b157 : ¬ v 157 := u13x0 (d19333 v h) (neg2 b37) b31 (neg2 b2) b34 (neg2 b83) b21 (neg2 b29) b41 (neg2 b26) b3 b74 b18
  have b77 : v 77 := u8x6 (d18998 v h) b41 b79 (neg2 b115) b80 b157 (neg2 b158) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b27 : v 27 := u5x0 h.g15.c1715 (neg2 b77) b74 b31 b32
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u6x6 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)

theorem d19335 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b116 : ¬ v 116 := u12x0 (d19330 v h) b21 (neg2 b29) (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b34 : v 34 := u12x0 (d19334 v h) (neg2 b115) b21 (neg2 b29) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b2 : ¬ v 2 := u7x6 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b26)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  exact u5x5 h.g15.c1819 b33 b37 b66 (neg2 b83) b68

theorem d19336 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 23 ∨ ¬ v 32 ∨ v 77 ∨ ¬ v 37 ∨ v 34 ∨ ¬ v 116 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b42 : v 42 := u10x0 (d18993 v h) (neg2 b87) b41 b4 b190 b226 b193 b229 b3 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b39 : ¬ v 39 := u4x3 h.g5.c418 (neg2 b22) (neg2 b23) (neg2 b38)
  have b45 : v 45 := u5x1 h.g18.c2305 b43 b74 b75 b48
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b11 : ¬ v 11 := u4x0 h.g0.c54 (neg2 b13) (neg2 b22) (neg2 b23)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d19337 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 37 ∨ v 34 ∨ ¬ v 116 ∨ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  have b4 : v 4 := u15x0 (d19336 v h) (neg2 b23) (neg2 b32) b77 (neg2 b37) b34 (neg2 b116) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b10 : ¬ v 10 := u6x2 (d18921 v h) (neg2 b4) (neg2 b8) (neg2 b2) b189 b153
  have b16 : ¬ v 16 := u4x1 h.g2.c237 (neg2 b4) (neg2 b26) (neg2 b32)
  exact u5x5 h.g11.c1176 b6 b10 (neg2 b70) b75 b16

theorem d19338 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 77 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b27 : v 27 := u4x3 (d17357 v h) b106 b107 (neg2 b77)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d19339 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 34 ∨ ¬ v 116 ∨ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : v 77 := u14x0 (d19337 v h) (neg2 b37) b34 (neg2 b116) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b76 : v 76 := u12x8 (d18919 v h) b154 b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) (neg2 b158) b101 b74
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b172 : ¬ v 172 := u5x3 (d17191 v h) b29 (neg2 b78) b171 b170
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b135 : ¬ v 135 := u3x0 h.g24.c3344 (neg2 b76) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b208 : ¬ v 208 := u5x2 (d17247 v h) b29 (neg2 b78) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17295 v h) b29 (neg2 b78) b243 b242
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d19340 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  exact u5x5 h.g18.c2308 b43 b45 b74 (neg2 b87) b48

theorem d19341 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 9 ∨ v 193 ∨ v 229 ∨ ¬ v 2 ∨ v 157 ∨ v 29 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b42 : ¬ v 42 := u8x0 (d19340 v h) (neg2 b32) (neg2 b5) (neg2 b87) (neg2 b9) (neg2 b2) (neg2 b26) b74
  have b4 : v 4 := u10x3 (d18993 v h) b42 (neg2 b87) b41 b190 b226 b193 b229 b3 (neg2 b70)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b16 : ¬ v 16 := u4x1 h.g2.c237 (neg2 b4) (neg2 b26) (neg2 b32)
  exact u5x5 h.g11.c1176 b6 b10 (neg2 b70) b75 b16

theorem d19342 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 116 ∨ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b37 : ¬ v 37 := u13x0 (d19339 v h) b34 (neg2 b116) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b77 : v 77 := u14x0 (d19341 v h) (neg2 b9) b193 b229 (neg2 b2) b157 b29 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b45 : ¬ v 45 := u4x3 h.g1.c122 (neg2 b2) (neg2 b9) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  exact u5x5 h.g17.c2156 b41 b45 (neg2 b86) b47 b68

theorem d19343 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 157 ∨ ¬ v 84 ∨ v 29 ∨ v 189 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u6x3 (d19315 v h) (neg2 b2) b153 (neg2 b70) b189 (neg2 b34)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b37 : v 37 := u6x2 (d19253 v h) b75 (neg2 b84) (neg2 b34) (neg2 b2) b74
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b42 : v 42 := u10x0 (d18993 v h) (neg2 b87) b41 b4 b190 b226 b193 b229 b3 (neg2 b70)
  have b32 : v 32 := u5x4 h.g15.c1736 b27 b29 b74 b75
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  exact u5x5 h.g18.c2308 b43 b45 b74 (neg2 b87) b48

theorem d19344 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 37 ∨ v 2 ∨ ¬ v 34 ∨ v 157 ∨ v 72 ∨ v 68 ∨ v 80 ∨ v 79 ∨ v 41 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d19345 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 2 ∨ ¬ v 34 ∨ v 157 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 189 ∨ v 112 ∨ v 111 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b11 : v 11 := u5x0 (d16370 v h) b2 b41 b3 b4
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : v 27 := u4x3 (d17357 v h) b106 b107 (neg2 b77)
  have b110 : v 110 := u6x1 (d18416 v h) b111 (neg2 b11) (neg2 b22) b112 (neg2 b73)
  have b43 : ¬ v 43 := u7x4 (d15736 v h) b71 b2 (neg2 b5) b42 b72 b69
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b20 : ¬ v 20 := u4x2 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b22)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d19346 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 2 ∨ ¬ v 34 ∨ v 157 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : v 77 := u12x0 (d19344 v h) (neg2 b37) b2 (neg2 b34) b157 b72 b68 b80 b79 b41 b3 b101
  have b4 : v 4 := u17x0 (d19345 v h) (neg2 b77) (neg2 b37) b2 (neg2 b34) b157 b72 b68 (neg2 b84) b189 b112 b111 b41 (neg2 b26) b3 b106 b18
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  exact u4x4 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8) (neg2 b14)

theorem d19347 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 29 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b34 : v 34 := u12x0 (d19342 v h) (neg2 b116) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u11x0 (d19343 v h) (neg2 b34) b157 (neg2 b84) b29 b189 b41 (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b37 : ¬ v 37 := u15x0 (d19346 v h) b2 (neg2 b34) b157 b72 b68 (neg2 b84) b189 b80 b79 b41 (neg2 b26) b3 b106 b18
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b14 : ¬ v 14 := u9x5 (d18074 v h) b2 b157 b153 (neg2 b70) (neg2 b39) b156 b154 b189
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b47 : ¬ v 47 := u4x3 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g17.c2147 b41 b45 b66 b47 b68

theorem d19348 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 4 ∨ v 81 ∨ v 76 ∨ v 77 ∨ ¬ v 2 ∨ v 34 ∨ v 29 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b235 : v 235 := u5x4 h.g35.c4513 b18 b34 (neg2 b158) (neg2 b194)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  exact u6x6 (d16969 v h) b4 (neg2 b158) b308 b305 b307 (neg2 b70)

theorem d19349 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 337 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u6x6 (d17026 v h) (neg2 b230) b18 b337 b338 b339 (neg2 b75)

theorem d19350 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 34 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b29 : ¬ v 29 := u11x0 (d19335 v h) (neg2 b78) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b116 : ¬ v 116 := u11x0 (d19347 v h) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u8x4 (d18998 v h) b41 b79 (neg2 b115) b80 (neg2 b158) b77 b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b33 : ¬ v 33 := u14x10 (d18916 v h) (neg2 b157) (neg2 b8) (neg2 b17) b71 b79 b80 b34 (neg2 b75) (neg2 b2) b189 b3 b77 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b27 : ¬ v 27 := u10x0 (d19349 v h) b337 (neg2 b75) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b4 : v 4 := u15x1 (d19348 v h) b27 b81 b76 b77 (neg2 b2) b34 b29 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b10 : ¬ v 10 := u6x2 (d18921 v h) (neg2 b4) (neg2 b8) (neg2 b2) b189 b153
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b6 : v 6 := u5x0 h.g11.c1171 b10 b74 b14 b76
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d19351 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 34 ∨ ¬ v 115 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b33 : ¬ v 33 := u7x0 (d15246 v h) b71 b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b27 : ¬ v 27 := u10x0 (d19349 v h) b337 (neg2 b75) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d19354 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 153 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b44 : v 44 := u5x0 h.g19.c2393 b45 (neg2 b86) b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d19355 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 153 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u10x0 (d19354 v h) (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b2) b189 b80 b79 b153 (neg2 b70)
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b44 : ¬ v 44 := u4x3 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42)
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  exact u3x3 h.g22.c3173 (neg2 b110) (neg2 b86) b44

theorem d19356 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 157 ∨ ¬ v 4 ∨ ¬ v 35 ∨ ¬ v 75 ∨ v 34 ∨ ¬ v 115 ∨ v 189 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b33 : ¬ v 33 := u4x2 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b39)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b73 : v 73 := u5x1 h.g10.c1117 b6 b74 b14 b76
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  exact u12x12 (d18673 v h) b34 b281 b23 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81

theorem d19357 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 143 ∨ v 76 ∨ ¬ v 77 ∨ v 142 ∨ ¬ v 2 ∨ v 29 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b27 : v 27 := u5x0 h.g15.c1740 b29 b74 b31 b76
  have b144 : ¬ v 144 := u5x2 (d17147 v h) (neg2 b77) b31 b142 b143
  have b337 : v 337 := u10x1 (d19349 v h) (neg2 b27) (neg2 b75) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  exact u2x2 h.g51.c7059 (neg2 b337) b144

theorem d19358 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u11x0 (d19335 v h) (neg2 b78) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b116 : ¬ v 116 := u11x0 (d19347 v h) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b77 : v 77 := u12x0 (d19350 v h) b34 (neg2 b78) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b4 : v 4 := u12x0 (d19351 v h) (neg2 b35) (neg2 b75) (neg2 b2) b34 (neg2 b115) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b86 : ¬ v 86 := u8x0 (d19355 v h) (neg2 b4) (neg2 b2) b189 b80 b79 b153 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b31 : v 31 := u13x0 (d19357 v h) b143 b76 (neg2 b77) b142 (neg2 b2) b29 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b37 : ¬ v 37 := u14x1 (d19356 v h) (neg2 b31) (neg2 b157) (neg2 b4) (neg2 b35) (neg2 b75) b34 (neg2 b115) b189 (neg2 b17) (neg2 b26) b3 b74 b18
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b10 : ¬ v 10 := u4x3 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4)
  exact u5x5 h.g11.c1180 b6 b10 (neg2 b70) b14 b76

theorem d19359 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 74 ∨ ¬ v 34 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : v 27 := u8x3 (d18692 v h) (neg2 b34) (neg2 b26) (neg2 b2) b189 b76 b153 b74
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d19360 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ v 156 ∨ v 189 ∨ v 154 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u6x3 (d19315 v h) (neg2 b2) b153 (neg2 b70) b189 (neg2 b34)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  exact u7x7 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 (neg2 b34) b189 b153

theorem d19361 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 38 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 83 ∨ v 80 ∨ v 79 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b36 : v 36 := u5x0 h.g17.c2026 b77 b38 (neg2 b83) b80
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d19362 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 72 ∨ ¬ v 46 ∨ ¬ v 45 ∨ ¬ v 37 ∨ ¬ v 34 ∨ v 71 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d19363 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u11x0 (d19335 v h) (neg2 b78) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b116 : ¬ v 116 := u11x0 (d19347 v h) b29 (neg2 b78) b189 b80 b79 b41 (neg2 b26) b3 b74 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b34 : v 34 := u11x0 (d19358 v h) (neg2 b78) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u9x0 (d19360 v h) (neg2 b34) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b53 : ¬ v 53 := u8x0 (d19362 v h) b72 (neg2 b46) (neg2 b45) (neg2 b37) (neg2 b34) b71 b69
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d19364 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 77 ∨ v 189 ∨ ¬ v 26 ∨ v 153 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b27 : v 27 := u5x0 h.g15.c1715 (neg2 b77) b74 b31 b32
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d19365 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 156 ∨ ¬ v 2 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 154 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  exact u8x8 (d19355 v h) (neg2 b86) (neg2 b4) (neg2 b2) b189 b80 b79 b153 b101

theorem d19366 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u10x0 (d19363 v h) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b2 : v 2 := u5x0 h.g34.c4420 b34 b153 b189 b225
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b29 : ¬ v 29 := u7x0 (d19364 v h) (neg2 b2) (neg2 b77) b189 (neg2 b26) b153 b74
  have b157 : v 157 := u9x0 (d19365 v h) b156 (neg2 b2) b189 b80 b79 b154 b3 b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b31 : v 31 := u13x0 (d19357 v h) b143 b76 (neg2 b77) b142 (neg2 b2) b29 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b4 : v 4 := u12x0 (d19351 v h) (neg2 b35) (neg2 b75) (neg2 b2) b34 (neg2 b115) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u14x1 (d19356 v h) (neg2 b31) (neg2 b157) (neg2 b4) (neg2 b35) (neg2 b75) b34 (neg2 b115) b189 (neg2 b17) (neg2 b26) b3 b74 b18
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d19367 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 77 ∨ v 189 ∨ v 154 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b156 : v 156 := u9x2 (d19360 v h) (neg2 b2) (neg2 b34) b189 b154 (neg2 b26) b3 b74 b18
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d19370 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 2 ∨ v 33 ∨ ¬ v 34 ∨ v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u15x15 (d19346 v h) (neg2 b37) b2 (neg2 b34) b157 b72 b68 (neg2 b84) b189 b80 b79 b41 (neg2 b26) b3 b106 b18

theorem d19371 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 34 ∨ v 78 ∨ v 80 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b44 : v 44 := u5x0 h.g18.c2384 b45 b78 b79 b80
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42) (neg2 b44)

theorem d19372 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 156 ∨ ¬ v 34 ∨ v 78 ∨ v 80 ∨ v 79 ∨ v 154 ∨ ¬ v 158 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b37 : ¬ v 37 := u7x0 (d19371 v h) (neg2 b42) (neg2 b4) (neg2 b34) b78 b80 b79
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d19373 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u10x0 (d19363 v h) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b34 : v 34 := u10x0 (d19366 v h) b189 b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b2 : ¬ v 2 := u9x0 (d19367 v h) (neg2 b34) (neg2 b77) b189 b154 (neg2 b26) b3 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b156 : ¬ v 156 := u12x0 (d19370 v h) b2 b33 (neg2 b34) b189 b80 b79 b41 (neg2 b26) b3 b106 b18
  have b157 : v 157 := u9x0 (d19372 v h) b156 (neg2 b34) b78 b80 b79 b154 (neg2 b158) b101
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b11 : v 11 := u5x0 (d16370 v h) b2 b41 b3 b4
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b21 : ¬ v 21 := u4x0 h.g5.c443 (neg2 b22) (neg2 b45) (neg2 b46)
  have b20 : ¬ v 20 := u4x2 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b22)
  exact u5x5 h.g13.c1490 b20 b21 b78 b79 b80

theorem d19374 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 226 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 230 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  exact u5x5 (d16901 v h) b94 b226 (neg2 b230) b228 b229

theorem d19375 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 226 ∨ v 49 ∨ v 34 ∨ v 94 ∨ ¬ v 230 ∨ ¬ v 189 ∨ ¬ v 17 ∨ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b229 : v 229 := u5x4 (d16901 v h) b94 b226 (neg2 b230) b228
  have b84 : ¬ v 84 := u3x1 h.g31.c3951 (neg2 b229) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b72 : v 72 := u8x0 (d18923 v h) (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b69 b18
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  exact u4x4 (d17217 v h) b3 b188 b187 (neg2 b189)

theorem d19376 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 57 ∨ ¬ v 230 ∨ ¬ v 189 ∨ v 80 ∨ v 79 ∨ v 154 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b50 : v 50 := u5x3 h.g35.c4517 b18 b34 (neg2 b158) (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b73 : v 73 := u4x1 (d11564 v h) (neg2 b57) (neg2 b33) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b156 : ¬ v 156 := u8x0 (d19374 v h) b226 b58 (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b75 : ¬ v 75 := u10x0 (d19375 v h) b226 b49 b34 b94 (neg2 b230) (neg2 b189) (neg2 b17) b3 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  exact u8x8 (d18945 v h) b156 b80 b79 b154 b157 (neg2 b158) b77 b101

theorem d19377 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 58 ∨ ¬ v 2 ∨ ¬ v 230 ∨ ¬ v 26 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b226 : v 226 := u8x1 (d19374 v h) (neg2 b156) b58 (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : ¬ v 73 := u3x1 h.g31.c3925 (neg2 b226) b18
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d19381 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 112 ∨ v 111 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  exact u4x4 (d17369 v h) b7 b110 b111 b112

theorem d19382 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 80 ∨ v 79 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b44 : ¬ v 44 := u7x0 (d19381 v h) (neg2 b2) (neg2 b42) (neg2 b4) b112 b111 (neg2 b70)
  have b45 : v 45 := u5x1 h.g19.c2393 b44 (neg2 b86) b79 b80
  have b110 : ¬ v 110 := u3x0 h.g22.c3173 (neg2 b86) b44
  have b10 : ¬ v 10 := u4x1 h.g3.c290 (neg2 b4) (neg2 b42) (neg2 b45)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d19383 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u9x0 (d19373 v h) b80 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b2 : v 2 := u3x1 (d17385 v h) b275 (neg2 b230)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b34 : v 34 := u12x0 (d19376 v h) (neg2 b57) (neg2 b230) (neg2 b189) b80 b79 b154 (neg2 b17) (neg2 b26) b3 b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b156 : ¬ v 156 := u7x0 (d19377 v h) b58 (neg2 b2) (neg2 b230) (neg2 b26) b74 b18
  have b86 : ¬ v 86 := u7x0 (d19382 v h) (neg2 b2) (neg2 b42) (neg2 b4) b80 b79 (neg2 b70)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g28.c3678 (neg2 b187) (neg2 b83) b33

theorem d19384 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 2 ∨ v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b80 : v 80 := u8x0 (d19383 v h) b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b76 : v 76 := u6x2 (d19137 v h) b75 (neg2 b2) (neg2 b26) b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b29 : v 29 := u5x1 h.g15.c1735 b27 b74 b75 (neg2 b80)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b42 : ¬ v 42 := u15x0 (d19326 v h) b243 b207 b75 (neg2 b87) b254 b182 b218 (neg2 b2) b68 (neg2 b29) b41 (neg2 b26) b282 b74
  have b4 : v 4 := u10x3 (d18993 v h) b42 (neg2 b87) b41 b190 b226 b193 b229 b3 (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d19385 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 111 ∨ ¬ v 26 ∨ ¬ v 70 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u5x1 (d19338 v h) b107 (neg2 b2) (neg2 b26) b106
  have b44 : ¬ v 44 := u7x0 (d19381 v h) (neg2 b2) (neg2 b42) (neg2 b4) b112 b111 (neg2 b70)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  exact u3x3 h.g22.c3173 (neg2 b110) (neg2 b86) b44

theorem d19386 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 77 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 189 ∨ v 79 ∨ v 153 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b40 : ¬ v 40 := u4x3 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b37)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19387 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 72 ∨ ¬ v 107 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b71 : v 71 := u5x3 h.g19.c2511 b50 b69 b54 b72
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d19388 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 107 ∨ ¬ v 4 ∨ v 34 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b230 : v 230 := u11x0 (d19387 v h) b72 (neg2 b107) (neg2 b4) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b194 : ¬ v 194 := u5x3 h.g35.c4514 b18 b34 (neg2 b158) (neg2 b230)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b71 : v 71 := u5x3 h.g20.c2836 b58 b69 b62 b72
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d19389 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 8 ∨ ¬ v 107 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 34 ∨ ¬ v 2 ∨ v 111 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b72 : v 72 := u11x1 (d19387 v h) b230 (neg2 b107) (neg2 b4) (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 (neg2 b25) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b235 : v 235 := u5x4 h.g35.c4513 b18 b34 (neg2 b158) (neg2 b194)
  have b112 : ¬ v 112 := u3x0 h.g22.c3186 (neg2 b72) b8
  have b122 : ¬ v 122 := u4x2 (d17366 v h) b266 b267 b18
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b44 : ¬ v 44 := u7x0 (d19381 v h) (neg2 b2) (neg2 b42) (neg2 b4) b112 b111 (neg2 b70)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b204 : ¬ v 204 := u5x3 h.g38.c4956 b8 b122 b44 b230
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  exact u5x5 h.g37.c4818 b27 (neg2 b127) b43 b204 (neg2 b235)

theorem d19390 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 77 ∨ v 45 ∨ v 157 ∨ v 156 ∨ ¬ v 2 ∨ ¬ v 80 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b31 : ¬ v 31 := u4x1 h.g6.c544 (neg2 b26) (neg2 b42) (neg2 b47)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  exact u5x5 h.g15.c1714 b27 (neg2 b77) b74 b31 (neg2 b80)

theorem d19391 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 275 ∨ v 15 ∨ v 32 ∨ v 219 ∨ v 183 ∨ v 170 ∨ v 171 ∨ ¬ v 77 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b172 : ¬ v 172 := u5x3 (d17191 v h) b29 (neg2 b78) b171 b170
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b220 : ¬ v 220 := u5x2 (d17271 v h) (neg2 b77) b32 b218 b219
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b256 : v 256 := u4x3 h.g44.c6072 b148 b184 b220
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d19392 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ ¬ v 2 ∨ v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u10x0 (d19384 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b80 : v 80 := u8x0 (d19383 v h) b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b107 : v 107 := u9x0 (d19385 v h) (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b2) b111 (neg2 b26) (neg2 b70) b106
  have b10 : v 10 := u11x0 (d19388 v h) (neg2 b107) (neg2 b4) b34 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b77 : v 77 := u8x1 (d19386 v h) (neg2 b10) (neg2 b4) (neg2 b2) b189 b79 b153 (neg2 b70)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b230 : v 230 := u14x0 (d19389 v h) b8 (neg2 b107) (neg2 b42) (neg2 b4) b34 (neg2 b2) b111 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b50 : v 50 := u5x3 h.g35.c4517 b18 b34 (neg2 b158) (neg2 b230)
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b68 : v 68 := u12x0 (d19390 v h) (neg2 b77) b45 b157 b156 (neg2 b2) (neg2 b80) b41 (neg2 b26) b3 b101 b74
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b219 : ¬ v 219 := u2x0 h.g30.c3880 b91
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b15 : ¬ v 15 := u4x1 h.g1.c125 (neg2 b2) (neg2 b42) (neg2 b48)
  have b56 : ¬ v 56 := u4x3 h.g8.c713 (neg2 b42) (neg2 b48) (neg2 b50)
  have b208 : ¬ v 208 := u5x2 (d17246 v h) b45 (neg2 b86) b207 b206
  have b66 : v 66 := u5x2 h.g19.c2468 b49 b53 b67 b56
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b7 : v 7 := u4x2 (d7909 v h) b79 (neg2 b66) b15
  have b78 : ¬ v 78 := u10x0 (d19391 v h) b275 b15 b32 b219 b183 b170 b171 (neg2 b77) b29
  have b52 : v 52 := u5x0 h.g20.c2711 b53 b78 b79 b56
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d19393 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 157 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b35 : ¬ v 35 := u12x1 (d19351 v h) b4 (neg2 b75) (neg2 b2) b34 (neg2 b115) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b5 : v 5 := u5x0 h.g36.c4664 b35 b153 b189 b225
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b81 : ¬ v 81 := u5x1 h.g16.c1954 b35 b74 (neg2 b83) b76
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  exact u9x9 (d18665 v h) (neg2 b194) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18

theorem d19394 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 2 ∨ v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : ¬ v 156 := u10x0 (d19384 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b157 : v 157 := u10x0 (d19392 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b4 : v 4 := u11x0 (d19393 v h) (neg2 b157) b34 (neg2 b2) b189 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u8x0 (d19386 v h) b77 (neg2 b4) (neg2 b2) b189 b79 b153 (neg2 b70)
  have b107 : ¬ v 107 := u11x1 (d19388 v h) b10 (neg2 b4) b34 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b36 : ¬ v 36 := u4x2 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b40)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d19395 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b156 : ¬ v 156 := u10x0 (d19384 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b34 : ¬ v 34 := u9x1 (d19360 v h) (neg2 b2) b156 b189 b154 (neg2 b26) b3 b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b157 : v 157 := u10x0 (d19392 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b75 : v 75 := u6x0 (d19137 v h) (neg2 b2) b76 (neg2 b26) b74 b18
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b4 : v 4 := u11x0 (d19393 v h) (neg2 b157) b34 (neg2 b2) b189 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b77 : v 77 := u10x0 (d19394 v h) (neg2 b2) b189 b79 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b107 : v 107 := u5x0 (d19338 v h) (neg2 b77) (neg2 b2) (neg2 b26) b106
  have b29 : ¬ v 29 := u7x0 (d19364 v h) (neg2 b2) (neg2 b77) b189 (neg2 b26) b153 b74
  have b10 : v 10 := u11x0 (d19388 v h) (neg2 b107) (neg2 b4) b34 (neg2 b2) b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b31 : v 31 := u13x0 (d19357 v h) b143 b76 (neg2 b77) b142 (neg2 b2) b29 b41 (neg2 b17) (neg2 b26) b3 b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b37 : ¬ v 37 := u14x1 (d19356 v h) (neg2 b31) (neg2 b157) (neg2 b4) (neg2 b35) (neg2 b75) b34 (neg2 b115) b189 (neg2 b17) (neg2 b26) b3 b74 b18
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d19396 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 33 ∨ v 2 ∨ v 189 ∨ v 79 ∨ v 41 ∨ ¬ v 26 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b37 : v 37 := u5x1 h.g15.c1817 b33 b66 b67 (neg2 b84)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b77 : ¬ v 77 := u17x1 (d19345 v h) b4 (neg2 b37) b2 (neg2 b34) b157 b72 b68 (neg2 b84) b189 b112 b111 b41 (neg2 b26) b3 b106 b18
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b36 : v 36 := u5x0 h.g17.c2024 b77 b38 b79 (neg2 b84)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d19397 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 156 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u3x0 (d19325 v h) b74 b18
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b53 : ¬ v 53 := u8x0 (d19362 v h) b72 (neg2 b46) (neg2 b45) (neg2 b37) (neg2 b34) b71 b69
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d19398 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b44 : v 44 := u3x2 h.g22.c3173 (neg2 b110) (neg2 b86)
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42) (neg2 b44)

theorem d19399 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 45 ∨ v 37 ∨ ¬ v 42 ∨ ¬ v 86 ∨ v 33 ∨ ¬ v 34 ∨ v 66 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

end Cached8101.EightSquare
