import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup35

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18844 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 37 ∨ v 315 ∨ v 79 ∨ v 34 ∨ ¬ v 107 ∨ ¬ v 13 ∨ v 5 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 266 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b6 : ¬ v 6 := u8x0 (d18790 v h) (neg2 b8) b79 b80 (neg2 b43) b266 b153 b77
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b38 : v 38 := u9x0 (d18843 v h) b71 (neg2 b8) b80 (neg2 b37) b79 b34 b3 b77
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b12 : ¬ v 12 := u5x3 (d14563 v h) (neg2 b38) (neg2 b35) b5 b3
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b72 : v 72 := u5x4 h.g17.c2192 b42 b69 b46 b47
  exact u6x6 (d17066 v h) b4 (neg2 b158) (neg2 b72) b364 b363 b361

theorem d18845 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 115 ∨ v 198 ∨ ¬ v 17 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u6x4 (d15678 v h) b5 b198 (neg2 b199) (neg2 b70) b6
  have b197 : v 197 := u5x4 (d17224 v h) b5 b196 (neg2 b199) b198
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d18846 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u8x0 (d18842 v h) (neg2 b26) b33 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : ¬ v 27 := u8x6 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b2)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b80 : v 80 := u15x0 (d18844 v h) (neg2 b37) b315 b79 b34 (neg2 b107) (neg2 b13) b5 (neg2 b2) b189 (neg2 b43) b266 b3 b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b6 : v 6 := u7x0 (d18845 v h) (neg2 b115) b198 (neg2 b17) (neg2 b199) b5 (neg2 b70)
  have b72 : ¬ v 72 := u6x1 (d17389 v h) b33 (neg2 b6) b3 b9 (neg2 b107)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u5x5 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243 b242

theorem d18847 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 80 ∨ ¬ v 5 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b26 : ¬ v 26 := u7x0 (d18846 v h) b33 b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b34 : v 34 := u10x3 (d18835 v h) (neg2 b79) b156 b86 b27 b76 b3 b25 b74 b18
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b6 : ¬ v 6 := u7x6 (d18201 v h) (neg2 b8) (neg2 b43) b77 b80 (neg2 b5) b78
  have b12 : ¬ v 12 := u4x1 h.g3.c247 (neg2 b10) (neg2 b29) (neg2 b30)
  have b4 : ¬ v 4 := u8x0 (d18742 v h) (neg2 b34) (neg2 b2) b6 b189 b76 b153 b74
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b75 : ¬ v 75 := u5x3 h.g12.c1403 b18 (neg2 b73) b22 b72
  have b37 : ¬ v 37 := u4x2 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b38)
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d18848 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u7x0 (d18846 v h) b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b29 : ¬ v 29 := u9x0 (d18847 v h) b80 (neg2 b5) b33 b76 b3 b25 b74 b18
  have b27 : v 27 := u5x0 h.g15.c1737 b29 b74 (neg2 b79) b76
  have b35 : ¬ v 35 := u6x1 (d18518 v h) (neg2 b30) (neg2 b5) (neg2 b43) (neg2 b27) b189
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b8 : v 8 := u3x2 h.g22.c3178 (neg2 b111) (neg2 b71)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b41 : v 41 := u4x0 (d11926 v h) b87 b86 (neg2 b116)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  have b6 : ¬ v 6 := u7x6 (d18201 v h) (neg2 b8) (neg2 b43) b77 b80 (neg2 b5) b78
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b194 : ¬ v 194 := u5x2 (d11199 v h) b4 (neg2 b71) b3 b12
  have b230 : ¬ v 230 := u5x0 (d11202 v h) b4 (neg2 b71) b3 b12
  have b122 : ¬ v 122 := u5x1 h.g35.c4474 b18 b163 b199 b235
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18849 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u7x0 (d18846 v h) b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b80 : v 80 := u8x0 (d18848 v h) (neg2 b5) b33 b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b6 : ¬ v 6 := u6x3 (d13014 v h) b78 b25 (neg2 b115) (neg2 b70) (neg2 b5)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b27 : ¬ v 27 := u6x4 (d18518 v h) (neg2 b30) (neg2 b35) (neg2 b5) (neg2 b43) b189
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b28 : ¬ v 28 := u4x2 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b31)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b240 : ¬ v 240 := u6x0 (d17079 v h) b28 b371 b369 (neg2 b80) b370
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d18850 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 35 ∨ ¬ v 107 ∨ v 67 ∨ ¬ v 13 ∨ v 127 ∨ v 78 ∨ v 26 ∨ ¬ v 2 ∨ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b34 : ¬ v 34 := u9x3 (d18750 v h) b80 (neg2 b13) b127 b78 (neg2 b2) (neg2 b158) b77 b18
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b6 : ¬ v 6 := u10x4 (d18754 v h) (neg2 b79) (neg2 b35) b67 b26 (neg2 b27) b33 b3 b25 (neg2 b70)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d18851 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u7x0 (d18846 v h) b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b5 : ¬ v 5 := u7x0 (d18849 v h) b33 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b80 : v 80 := u14x0 (d18850 v h) (neg2 b35) (neg2 b107) b67 (neg2 b13) b127 b78 b26 (neg2 b2) b33 b3 b25 (neg2 b70) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b6 : v 6 := u7x0 (d18845 v h) (neg2 b115) b198 (neg2 b17) (neg2 b199) b5 (neg2 b70)
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  have b4 : ¬ v 4 := u12x0 (d18713 v h) b26 (neg2 b2) (neg2 b6) b27 b189 b33 b76 b3 b25 b74 b18
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b196 : v 196 := u5x1 (d17224 v h) b5 (neg2 b199) b198 b197
  have b154 : v 154 := u9x8 (d15426 v h) b18 b4 (neg2 b80) b101 b118 b111 b26 b27
  have b28 : v 28 := u6x1 (d17079 v h) (neg2 b240) b371 b369 (neg2 b80) b370
  have b66 : ¬ v 66 := u3x1 h.g28.c3732 (neg2 b196) b5
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  exact u4x4 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28) (neg2 b31)

theorem d18853 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 38 ∨ v 46 ∨ v 71 ∨ ¬ v 83 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u5x0 h.g15.c1864 b69 b38 (neg2 b83) b72
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d18854 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 72 ∨ ¬ v 17 ∨ ¬ v 115 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : v 198 := u7x2 (d18845 v h) b6 (neg2 b115) (neg2 b17) (neg2 b199) b5 (neg2 b70)
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d18855 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b26 : ¬ v 26 := u7x0 (d18846 v h) b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b5 : ¬ v 5 := u7x0 (d18849 v h) b33 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b80 : v 80 := u14x0 (d18850 v h) (neg2 b35) (neg2 b107) b67 (neg2 b13) b127 b78 b26 (neg2 b2) b33 b3 b25 (neg2 b70) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b27 : v 27 := u7x0 (d18851 v h) b33 b76 b3 b25 b74 b18
  have b46 : ¬ v 46 := u12x0 (d17952 v h) b69 b153 b25 (neg2 b27) (neg2 b35) (neg2 b43) b101 b71 b106 b189 b111
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b72 : v 72 := u8x0 (d18853 v h) b38 b46 b71 (neg2 b83) (neg2 b35) (neg2 b43) b69
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b6 : v 6 := u7x0 (d18854 v h) (neg2 b72) (neg2 b17) (neg2 b115) (neg2 b199) b5 (neg2 b70)
  have b9 : v 9 := u6x4 (d17389 v h) b33 (neg2 b72) (neg2 b6) b3 (neg2 b107)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18856 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 126 ∨ v 235 ∨ v 81 ∨ v 198 ∨ v 19 ∨ ¬ v 73 ∨ v 125 ∨ v 197 ∨ ¬ v 158 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d18857 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 92 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 154 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b75 : v 75 := u5x3 h.g16.c1979 b35 b37 b74 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d18859 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 43 ∨ v 27 ∨ ¬ v 92 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 230 ∨ v 122 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b126 : ¬ v 126 := u3x0 h.g24.c3289 (neg2 b92) b51
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b78 : v 78 := u6x5 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) (neg2 b35)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b34 : ¬ v 34 := u4x1 h.g7.c645 (neg2 b33) (neg2 b49) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b75 : v 75 := u5x3 h.g19.c2628 b51 b53 b74 b76
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u10x10 (d18835 v h) (neg2 b79) b156 b86 b34 b27 b76 b3 b25 b74 b18

theorem d18860 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 49 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : v 4 := u5x0 (d16636 v h) b154 b157 (neg2 b71) b3
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d18861 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : v 34 := u13x0 (d18860 v h) (neg2 b49) b72 b68 (neg2 b84) (neg2 b29) (neg2 b41) b2 (neg2 b26) (neg2 b17) b3 (neg2 b70) b18
  have b35 : v 35 := u13x1 (d18857 v h) (neg2 b34) (neg2 b49) (neg2 b92) (neg2 b84) (neg2 b29) (neg2 b41) b154 (neg2 b26) (neg2 b33) (neg2 b158) b74 b18
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  exact u17x17 (d18859 v h) (neg2 b35) b43 b27 (neg2 b92) (neg2 b29) (neg2 b41) b230 b122 b80 (neg2 b26) (neg2 b17) (neg2 b5) b76 b3 b25 b74 b18

theorem d18862 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 42 ∨ ¬ v 189 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  exact u9x9 (d12766 v h) (neg2 b230) b377 b349 b42 b293 b376 b348 b292 b101

theorem d18863 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u10x0 (d18861 v h) b80 (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b41 : v 41 := u5x0 (d18862 v h) b42 (neg2 b189) b3 b101
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b34 : v 34 := u10x3 (d18835 v h) (neg2 b79) b156 b86 b27 b76 b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u13x13 (d18857 v h) (neg2 b34) b35 (neg2 b49) (neg2 b92) (neg2 b84) (neg2 b29) (neg2 b41) b154 (neg2 b26) (neg2 b33) (neg2 b158) b74 b18

theorem d18864 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 43 ∨ v 27 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  exact u8x8 (d18701 v h) (neg2 b42) (neg2 b4) (neg2 b26) b6 b27 b43 b76 b74

theorem d18865 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u10x0 (d18861 v h) b80 (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u10x0 (d18863 v h) b80 (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b79 : v 79 := u14x0 (d18864 v h) b43 b27 b80 (neg2 b26) (neg2 b17) (neg2 b189) (neg2 b5) (neg2 b33) b76 b3 b77 b101 b74
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b175 : ¬ v 175 := u3x0 h.g27.c3603 (neg2 b84) b38
  have b11 : v 11 := u5x0 h.g41.c5483 b38 b153 b54 b225
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b308 : v 308 := u5x1 (d16964 v h) b176 b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b46 : v 46 := u5x2 h.g42.c5745 b30 b38 b54 (neg2 b248)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b41 : ¬ v 41 := u4x2 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b46)
  exact u5x5 (d18862 v h) b41 b42 (neg2 b189) b3 b101

theorem d18866 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 83 ∨ ¬ v 91 ∨ ¬ v 33 ∨ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b53 : v 53 := u5x1 h.g19.c2631 b51 b74 (neg2 b91) b76
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  exact u4x4 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49) (neg2 b53)

theorem d18867 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 234 ∨ v 126 ∨ v 27 ∨ v 43 ∨ ¬ v 29 ∨ v 230 ∨ v 122 ∨ ¬ v 91 ∨ ¬ v 115 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 158 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b73 : v 73 := u5x1 h.g19.c2577 b51 b74 (neg2 b91) b76
  have b53 : v 53 := u5x1 h.g19.c2631 b51 b74 (neg2 b91) b76
  have b125 : ¬ v 125 := u3x0 h.g24.c3281 (neg2 b91) b51
  have b233 : ¬ v 233 := u3x0 h.g31.c3978 (neg2 b91) b51
  have b78 : v 78 := u6x0 (d13014 v h) b25 (neg2 b115) (neg2 b6) (neg2 b70) (neg2 b5)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b127 : v 127 := u5x1 h.g35.c4462 b18 (neg2 b158) b50 b235
  exact u6x6 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125 b126

theorem d18868 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 230 ∨ v 122 ∨ ¬ v 91 ∨ ¬ v 115 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 158 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b43 : ¬ v 43 := u8x0 (d18866 v h) (neg2 b41) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b35 : ¬ v 35 := u19x0 (d18867 v h) b234 b126 b27 b43 (neg2 b29) b230 b122 (neg2 b91) (neg2 b115) (neg2 b26) (neg2 b17) (neg2 b5) (neg2 b33) b76 (neg2 b158) b25 b74 b18
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b45 : ¬ v 45 := u4x3 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b51 : v 51 := u5x0 h.g19.c2631 b53 b74 (neg2 b91) b76
  have b75 : v 75 := u5x3 h.g18.c2303 b43 b45 b74 b76
  have b19 : ¬ v 19 := u4x1 h.g5.c450 (neg2 b17) (neg2 b49) (neg2 b51)
  exact u10x10 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124

theorem d18869 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b80 : v 80 := u9x0 (d18865 v h) (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b43 : ¬ v 43 := u8x0 (d18866 v h) (neg2 b41) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  have b27 : v 27 := u17x0 (d18868 v h) (neg2 b41) (neg2 b29) b230 b122 (neg2 b91) (neg2 b115) (neg2 b80) (neg2 b26) (neg2 b17) (neg2 b5) (neg2 b33) b76 (neg2 b158) b25 b74 b18
  have b6 : ¬ v 6 := u8x2 (d18778 v h) (neg2 b27) (neg2 b29) (neg2 b244) (neg2 b26) b307 b3 (neg2 b70)
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b51 : v 51 := u5x3 h.g37.c4715 b6 b122 b43 b230
  have b34 : v 34 := u5x1 h.g34.c4423 b2 b153 (neg2 b194) b225
  exact u8x8 (d18774 v h) (neg2 b29) (neg2 b27) (neg2 b34) (neg2 b51) (neg2 b5) (neg2 b244) (neg2 b26) b153

theorem d18870 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 2 ∨ ¬ v 49 ∨ ¬ v 83 ∨ ¬ v 91 ∨ ¬ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b41 : ¬ v 41 := u8x1 (d18866 v h) (neg2 b43) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b33) b76 b74
  exact u5x5 (d18862 v h) b41 b42 (neg2 b189) b3 b101

theorem d18871 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 75 ∨ v 234 ∨ v 198 ∨ v 27 ∨ ¬ v 2 ∨ v 111 ∨ ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  have b73 : v 73 := u5x1 h.g19.c2577 b51 b74 (neg2 b91) b76
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u6x6 (d17229 v h) b19 (neg2 b73) b196 (neg2 b199) b198 b197

theorem d18872 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b80 : v 80 := u9x0 (d18865 v h) (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b79 : ¬ v 79 := u3x1 h.g28.c3677 (neg2 b187) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : v 2 := u9x0 (d18869 v h) (neg2 b26) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b43 : ¬ v 43 := u12x0 (d18870 v h) (neg2 b2) (neg2 b49) (neg2 b83) (neg2 b91) (neg2 b189) (neg2 b5) (neg2 b33) b76 b3 b101 b74
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b35 : ¬ v 35 := u16x0 (d18871 v h) (neg2 b75) b234 b198 b27 (neg2 b2) b111 (neg2 b49) (neg2 b91) (neg2 b17) (neg2 b5) (neg2 b33) b76 (neg2 b158) b74 b18
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b53 : ¬ v 53 := u4x3 h.g7.c648 (neg2 b33) (neg2 b37) (neg2 b49)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b51 : v 51 := u5x0 h.g19.c2631 b53 b74 (neg2 b91) b76
  have b19 : v 19 := u10x6 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b160 b196 b124
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d18873 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 7 ∨ v 274 ∨ ¬ v 41 ∨ v 342 ∨ v 78 ∨ v 343 ∨ ¬ v 17 ∨ v 275 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u4x4 (d16912 v h) b274 b275 (neg2 b252) b13

theorem d18874 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 41 ∨ ¬ v 199 ∨ v 230 ∨ ¬ v 240 ∨ v 78 ∨ v 26 ∨ v 343 ∨ ¬ v 17 ∨ v 275 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  have b43 : ¬ v 43 := u13x0 (d18873 v h) (neg2 b7) b274 (neg2 b41) b342 b78 b343 (neg2 b17) b275 (neg2 b5) (neg2 b33) b3 b25
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b27 : v 27 := u8x3 (d18718 v h) b80 b78 (neg2 b6) b43 b77 (neg2 b70) b106
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  exact u7x7 (d12376 v h) b71 b2 b72 b26 (neg2 b27) (neg2 b5) b69

theorem d18875 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 199 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b6 : ¬ v 6 := u7x6 (d18201 v h) (neg2 b8) (neg2 b43) b77 b80 (neg2 b5) b78
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b73 : v 73 := u4x3 (d17564 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  exact u6x6 (d17229 v h) b19 (neg2 b73) b196 (neg2 b199) b198 b197

theorem d18876 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 79 ∨ v 80 ∨ v 43 ∨ ¬ v 2 ∨ v 26 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b6 : ¬ v 6 := u8x2 (d18718 v h) b80 b78 b27 b43 b77 (neg2 b70) b106
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  exact u11x11 (d18691 v h) b26 (neg2 b2) b6 b27 b43 b118 b76 b3 b25 b74 b18

theorem d18877 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b26 : ¬ v 26 := u8x0 (d18872 v h) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b2 : v 2 := u16x0 (d18874 v h) (neg2 b41) (neg2 b199) b230 (neg2 b240) b78 b26 b343 (neg2 b17) b275 (neg2 b5) (neg2 b33) b3 b25 (neg2 b70) b106
  have b43 : ¬ v 43 := u12x0 (d18875 v h) (neg2 b2) (neg2 b41) (neg2 b199) b78 (neg2 b17) (neg2 b5) (neg2 b33) b3 b25 (neg2 b70) b18
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b27 : v 27 := u11x0 (d18876 v h) (neg2 b79) b80 b43 (neg2 b2) b26 b76 b3 b25 b74 b18
  have b7 : ¬ v 7 := u4x1 h.g0.c70 (neg2 b5) (neg2 b27) (neg2 b28)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d18878 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u8x0 (d18872 v h) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18877 v h) (neg2 b189) (neg2 b5) b76 b3 b25 b74 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b79 : ¬ v 79 := u3x1 h.g28.c3677 (neg2 b187) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : ¬ v 107 := u3x0 h.g22.c3149 (neg2 b91) b51
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d18879 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 87 ∨ v 85 ∨ ¬ v 8 ∨ v 71 ∨ v 79 ∨ ¬ v 43 ∨ ¬ v 34 ∨ v 2 ∨ v 80 ∨ ¬ v 5 ∨ v 69 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b72 : v 72 := u7x2 (d16532 v h) (neg2 b43) (neg2 b5) (neg2 b34) (neg2 b35) b69 b71
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b38 : ¬ v 38 := u4x1 h.g7.c632 (neg2 b35) (neg2 b43) (neg2 b46)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d18880 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 34 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b35 : ¬ v 35 := u13x0 (d18879 v h) b87 b85 (neg2 b8) b71 b79 (neg2 b43) (neg2 b34) b2 b80 (neg2 b5) b69 b77
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b68 : v 68 := u5x4 h.g13.c1572 b25 b29 b66 b67
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u5x5 (d14363 v h) b3 b2 (neg2 b4) (neg2 b68) (neg2 b11)

theorem d18881 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 157 ∨ ¬ v 116 ∨ v 27 ∨ ¬ v 43 ∨ ¬ v 34 ∨ v 154 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b71 : v 71 := u7x6 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) (neg2 b35) b69
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : v 4 := u5x0 (d16636 v h) b154 b157 (neg2 b71) b3
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d18882 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 35 ∨ v 41 ∨ ¬ v 116 ∨ ¬ v 43 ∨ v 2 ∨ v 189 ∨ ¬ v 5 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b75 : v 75 := u5x3 h.g16.c1979 b35 b37 b74 (neg2 b84)
  have b39 : v 39 := u5x3 h.g16.c1985 b35 b37 b74 (neg2 b84)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u4x2 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b47)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d18883 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 116 ∨ ¬ v 17 ∨ v 27 ∨ ¬ v 43 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b35 : ¬ v 35 := u13x0 (d18881 v h) b157 (neg2 b116) b27 (neg2 b43) (neg2 b34) b154 (neg2 b26) (neg2 b5) b76 b3 b74 b18
  have b37 : v 37 := u11x0 (d18882 v h) b35 b41 (neg2 b116) (neg2 b43) b2 b189 (neg2 b5) b3 b74 b18
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u6x6 (d18731 v h) (neg2 b86) b80 (neg2 b4) b79 b77 b101

theorem d18884 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 37 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 69 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b75 : v 75 := u5x3 h.g16.c1979 b35 b37 b74 (neg2 b84)
  have b39 : v 39 := u5x3 h.g16.c1985 b35 b37 b74 (neg2 b84)
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d18885 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 27 ∨ ¬ v 43 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u14x0 (d18880 v h) (neg2 b17) (neg2 b43) (neg2 b34) b2 b80 (neg2 b26) (neg2 b5) (neg2 b33) b76 b3 b25 (neg2 b70) b74
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b79 : v 79 := u16x0 (d18883 v h) (neg2 b116) (neg2 b17) b27 (neg2 b43) b2 b80 (neg2 b26) b189 (neg2 b5) (neg2 b33) b76 b3 b77 b74 b18
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b41 : ¬ v 41 := u11x0 (d18884 v h) b37 b72 (neg2 b84) (neg2 b17) (neg2 b43) (neg2 b34) (neg2 b33) b69 b74 b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b35 : v 35 := u11x1 (d18882 v h) b37 b41 (neg2 b116) (neg2 b43) b2 b189 (neg2 b5) b3 b74 b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u13x13 (d18881 v h) (neg2 b35) b157 (neg2 b116) b27 (neg2 b43) (neg2 b34) b154 (neg2 b26) (neg2 b5) b76 b3 b74 b18

theorem d18886 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 43 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b17 : ¬ v 17 := u12x0 (d18885 v h) b27 (neg2 b43) b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b6 : ¬ v 6 := u6x5 (d15295 v h) b80 (neg2 b107) b77 b27 (neg2 b5)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b35 : v 35 := u5x0 h.g16.c1930 b73 b74 b39 b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : v 72 := u7x2 (d16532 v h) (neg2 b43) (neg2 b5) (neg2 b34) (neg2 b35) b69 b71
  exact u3x3 h.g23.c3219 (neg2 b116) (neg2 b72) b3

theorem d18887 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 5 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b32 : v 32 := u5x4 h.g14.c1598 b25 b29 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18888 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 166 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 120 ∨ ¬ v 78 ∨ ¬ v 75 ∨ v 41 ∨ ¬ v 8 ∨ v 6 ∨ v 67 ∨ ¬ v 17 ∨ v 43 ∨ ¬ v 34 ∨ v 66 ∨ v 226 ∨ v 190 ∨ v 154 ∨ v 118 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 158 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b20 : ¬ v 20 := u4x1 h.g4.c395 (neg2 b17) (neg2 b33) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u7x1 (d16844 v h) b7 (neg2 b78) b238 b202 b28 b166
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b42 : v 42 := u12x0 (d18639 v h) (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d18889 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ v 166 ∨ ¬ v 75 ∨ v 6 ∨ v 79 ∨ v 67 ∨ ¬ v 17 ∨ v 43 ∨ ¬ v 34 ∨ v 66 ∨ v 226 ∨ v 190 ∨ v 154 ∨ v 118 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b36 : ¬ v 36 := u27x0 (d18888 v h) (neg2 b29) (neg2 b35) b166 b156 b228 b192 b120 (neg2 b78) (neg2 b75) b41 (neg2 b8) b6 b67 (neg2 b17) b43 (neg2 b34) b66 b226 b190 b154 b118 (neg2 b26) (neg2 b5) (neg2 b33) (neg2 b158) (neg2 b70)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  exact u5x5 h.g12.c1376 b18 b69 b22 (neg2 b75) b72

theorem d18890 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 156 ∨ v 71 ∨ v 2 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u5x2 (d14363 v h) b3 b2 (neg2 b68) (neg2 b11)
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18891 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 17 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b43 : ¬ v 43 := u11x1 (d18886 v h) b27 b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b75 : v 75 := u11x0 (d18679 v h) (neg2 b26) (neg2 b5) b2 b6 b27 b189 b43 b76 b3 b74
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : ¬ v 35 := u24x1 (d18889 v h) (neg2 b29) b166 (neg2 b75) b6 b79 b67 (neg2 b17) b43 (neg2 b34) b66 b226 b190 b154 b118 b80 (neg2 b26) b189 (neg2 b5) (neg2 b33) b3 b77 (neg2 b70) b18
  exact u5x5 h.g16.c1981 b35 b37 b74 (neg2 b83) b76

theorem d18892 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 116 ∨ ¬ v 17 ∨ v 43 ∨ v 27 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b75 : v 75 := u11x0 (d18679 v h) (neg2 b26) (neg2 b5) b2 b6 b27 b189 b43 b76 b3 b74
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u6x6 (d18731 v h) (neg2 b86) b80 (neg2 b4) b79 b77 b101

theorem d18893 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 9 ∨ ¬ v 29 ∨ v 72 ∨ v 68 ∨ ¬ v 17 ∨ v 43 ∨ ¬ v 34 ∨ v 226 ∨ v 190 ∨ v 154 ∨ v 118 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b88 : ¬ v 88 := u12x1 (d18639 v h) b42 b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d18894 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 35 ∨ v 157 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 34 ∨ v 154 ∨ ¬ v 26 ∨ v 76 ∨ ¬ v 158 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  exact u8x8 (d18700 v h) (neg2 b29) (neg2 b42) (neg2 b4) (neg2 b26) b6 b43 b76 b74

theorem d18895 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 9 ∨ v 68 ∨ v 43 ∨ v 27 ∨ v 2 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b6 : v 6 := u11x4 (d18679 v h) b75 (neg2 b26) (neg2 b5) b2 b27 b189 b43 b76 b3 b74
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  exact u4x4 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6) (neg2 b10)

theorem d18896 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b43 : ¬ v 43 := u11x1 (d18886 v h) b27 b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u11x0 (d18891 v h) (neg2 b17) b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b79 : v 79 := u16x0 (d18892 v h) (neg2 b116) (neg2 b17) b43 b27 b2 b80 (neg2 b26) b189 (neg2 b5) (neg2 b33) b76 b3 b77 b74 b18
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b41 : ¬ v 41 := u18x0 (d18893 v h) (neg2 b9) (neg2 b29) b72 b68 (neg2 b17) b43 (neg2 b34) b226 b190 b154 b118 (neg2 b26) (neg2 b5) (neg2 b33) b3 (neg2 b70) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u13x0 (d18895 v h) (neg2 b9) b68 b43 b27 b2 (neg2 b26) b189 (neg2 b5) b76 b3 b74 b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b6 : ¬ v 6 := u13x4 (d18723 v h) (neg2 b4) (neg2 b26) (neg2 b34) b66 b27 b189 b43 b76 b3 b25 (neg2 b70) b74
  exact u8x8 (d18700 v h) (neg2 b29) (neg2 b42) (neg2 b4) (neg2 b26) b6 b43 b76 b74

theorem d18897 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b43 : ¬ v 43 := u11x1 (d18886 v h) b27 b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b17 : ¬ v 17 := u10x0 (d18896 v h) b2 b80 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b6 : ¬ v 6 := u6x5 (d15295 v h) b80 (neg2 b107) b77 b27 (neg2 b5)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b4 : v 4 := u5x0 (d18693 v h) b307 (neg2 b230) b3 (neg2 b70)
  exact u4x4 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d18898 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 43 ∨ v 2 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b80 : v 80 := u9x1 (d18897 v h) b2 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d18899 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 30 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 17 ∨ v 156 ∨ v 80 ∨ ¬ v 29 ∨ v 78 ∨ ¬ v 43 ∨ v 2 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b37 : v 37 := u11x1 (d18884 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b43) (neg2 b34) (neg2 b33) b69 b74 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  exact u16x16 (d18822 v h) (neg2 b10) (neg2 b8) (neg2 b157) b4 (neg2 b37) (neg2 b30) b72 b80 (neg2 b29) (neg2 b5) b78 b2 b189 (neg2 b43) b3 b77

theorem d18900 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 43 ∨ v 2 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u9x0 (d18898 v h) (neg2 b43) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b41 : ¬ v 41 := u19x0 (d18899 v h) (neg2 b30) b72 b68 (neg2 b84) (neg2 b17) b156 b80 (neg2 b29) b78 (neg2 b43) b2 b189 (neg2 b5) (neg2 b33) b3 b77 b74 b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b6 : ¬ v 6 := u4x1 h.g3.c288 (neg2 b4) (neg2 b42) (neg2 b43)
  have b35 : ¬ v 35 := u4x1 h.g7.c624 (neg2 b34) (neg2 b42) (neg2 b43)
  have b37 : v 37 := u11x0 (d18882 v h) b35 b41 (neg2 b116) (neg2 b43) b2 b189 (neg2 b5) b3 b74 b18
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u13x13 (d18823 v h) b10 (neg2 b11) b72 b68 b80 b6 b78 b66 b76 b3 b77 (neg2 b70) b18

theorem d18901 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 2 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u9x0 (d18898 v h) (neg2 b43) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u9x0 (d18900 v h) (neg2 b43) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d18902 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 29 ∨ v 27 ∨ ¬ v 26 ∨ v 43 ∨ v 2 ∨ v 189 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b75 : v 75 := u11x0 (d18679 v h) (neg2 b26) (neg2 b5) b2 b6 b27 b189 b43 b76 b3 b74
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d18903 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 17 ∨ v 72 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 33 ∨ v 69 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u7x7 (d15161 v h) b72 b71 b18 b42 b69 (neg2 b41) (neg2 b17)

theorem d18904 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 11 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 115 ∨ ¬ v 26 ∨ v 43 ∨ ¬ v 34 ∨ v 2 ∨ v 76 ∨ v 3 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b157 : v 157 := u12x2 (d18894 v h) b156 (neg2 b35) (neg2 b29) b43 (neg2 b34) b154 (neg2 b26) b76 (neg2 b158) b101 b74
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u5x5 h.g17.c2187 b42 b69 b46 b71 (neg2 b88)

theorem d18905 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 2 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : ¬ v 43 := u8x0 (d18901 v h) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b80 : v 80 := u9x1 (d18897 v h) b2 (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u7x0 (d18887 v h) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b72 : ¬ v 72 := u12x0 (d18902 v h) (neg2 b29) b27 (neg2 b26) b43 b2 b189 (neg2 b5) b76 b3 b74 b18
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b41 : v 41 := u13x0 (d18904 v h) (neg2 b11) (neg2 b9) (neg2 b29) (neg2 b115) (neg2 b26) b43 (neg2 b34) b2 b76 b3 b101 b74
  have b17 : ¬ v 17 := u8x1 (d18903 v h) (neg2 b41) b72 b71 (neg2 b34) (neg2 b33) b69 b18
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  exact u5x5 h.g14.c1681 b27 b73 b74 b75 (neg2 b80)

theorem d18906 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b43 : ¬ v 43 := u8x0 (d18901 v h) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b26 : ¬ v 26 := u8x0 (d18905 v h) b2 (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b6 : v 6 := u9x2 (d18677 v h) b26 b2 b27 b43 b266 (neg2 b158) b25 b101
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u3x3 h.g23.c3221 (neg2 b116) (neg2 b80) b25

theorem d18907 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 80 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b81 : ¬ v 81 := u4x2 (d17359 v h) b106 b107 b35
  have b230 : v 230 := u10x2 (d18833 v h) (neg2 b115) b35 b4 (neg2 b75) b42 b76 b3 b74 b18
  exact u12x12 (d18711 v h) (neg2 b230) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18

theorem d18908 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b115 : ¬ v 115 := u14x0 (d18907 v h) b80 b79 (neg2 b26) (neg2 b43) (neg2 b2) b189 (neg2 b5) (neg2 b33) b76 b3 b77 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41) (neg2 b46)

theorem d18909 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 115 ∨ v 234 ∨ v 126 ∨ v 162 ∨ v 198 ∨ v 124 ∨ ¬ v 75 ∨ v 27 ∨ v 160 ∨ ¬ v 43 ∨ ¬ v 33 ∨ v 76 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b196 : v 196 := u10x8 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b124
  exact u3x3 h.g28.c3735 (neg2 b196) (neg2 b78) b27

theorem d18910 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b79 : ¬ v 79 := u10x0 (d18835 v h) b156 b86 b34 b27 b76 b3 b25 b74 b18
  have b80 : v 80 := u13x0 (d18908 v h) b79 (neg2 b26) (neg2 b43) (neg2 b2) b189 (neg2 b5) (neg2 b33) b76 b3 b77 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b41 : ¬ v 41 := u15x0 (d18909 v h) (neg2 b115) b234 b126 b162 b198 b124 (neg2 b75) b27 b160 (neg2 b43) (neg2 b33) b76 b25 b74
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b46 : v 46 := u6x4 (d16828 v h) b42 b85 b69 b87 b71
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b12 : v 12 := u6x4 (d16827 v h) b22 b18 b11 (neg2 b75) b69
  have b30 : v 30 := u5x3 (d18838 v h) b22 b11 (neg2 b80) (neg2 b75)
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d18911 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 79 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u8x0 (d18910 v h) (neg2 b43) (neg2 b5) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b34 : v 34 := u10x3 (d18835 v h) (neg2 b79) b156 b86 b27 b76 b3 b25 b74 b18
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b37 : v 37 := u11x1 (d18884 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b43) (neg2 b34) (neg2 b33) b69 b74 b18
  have b71 : v 71 := u8x3 (d18903 v h) (neg2 b41) (neg2 b17) b72 (neg2 b34) (neg2 b33) b69 b18
  have b199 : ¬ v 199 := u12x3 (d18875 v h) (neg2 b43) (neg2 b2) (neg2 b41) b78 (neg2 b17) (neg2 b5) (neg2 b33) b3 b25 (neg2 b70) b18
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b122 : ¬ v 122 := u5x1 h.g35.c4474 b18 b163 b199 b235
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b12 : ¬ v 12 := u4x1 h.g3.c247 (neg2 b10) (neg2 b29) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18912 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b26 : ¬ v 26 := u8x0 (d18910 v h) (neg2 b43) (neg2 b5) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b27 : v 27 := u9x0 (d18911 v h) (neg2 b79) (neg2 b43) (neg2 b5) b76 b3 b25 b74 b18
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b41 : v 41 := u4x0 (d11926 v h) b87 b86 (neg2 b116)
  have b39 : ¬ v 39 := u4x1 h.g7.c622 (neg2 b33) (neg2 b41) (neg2 b47)
  have b13 : ¬ v 13 := u4x1 h.g1.c129 (neg2 b5) (neg2 b43) (neg2 b47)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18913 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u8x0 (d18910 v h) (neg2 b43) (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u8x0 (d18912 v h) (neg2 b43) (neg2 b5) b76 b3 b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  exact u2x2 (d7929 v h) (neg2 b85) b41

theorem d18915 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 157 ∨ ¬ v 8 ∨ v 71 ∨ v 79 ∨ v 80 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b37 : ¬ v 37 := u9x4 (d18843 v h) b38 b71 (neg2 b8) b80 b79 b34 b3 b77
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d18916 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 71 ∨ v 79 ∨ v 80 ∨ v 34 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 33 ∨ v 3 ∨ v 77 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b38 : v 38 := u11x0 (d18915 v h) (neg2 b157) (neg2 b8) b71 b79 b80 b34 (neg2 b2) b189 b3 b77
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b72 : v 72 := u5x4 h.g12.c1376 b18 b69 b22 (neg2 b75)
  have b20 : v 20 := u5x0 h.g13.c1457 b77 b22 (neg2 b75) b80
  have b4 : v 4 := u3x2 h.g26.c3484 (neg2 b157) (neg2 b72)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18917 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 80 ∨ v 34 ∨ ¬ v 75 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 33 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u14x0 (d18916 v h) (neg2 b8) (neg2 b17) b71 b79 b80 b34 (neg2 b75) (neg2 b2) b189 (neg2 b33) b3 b77 b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u6x6 (d18731 v h) (neg2 b86) b80 (neg2 b4) b79 b77 b101

theorem d18918 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 17 ∨ ¬ v 22 ∨ v 80 ∨ v 43 ∨ ¬ v 33 ∨ v 76 ∨ v 77 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2354 b77 b46 b47 b80
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g3.c299 (neg2 b8) (neg2 b10) (neg2 b44) (neg2 b45)

theorem d18919 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 157 ∨ v 156 ∨ v 27 ∨ ¬ v 26 ∨ v 43 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 158 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  exact u8x8 (d18701 v h) (neg2 b42) (neg2 b4) (neg2 b26) b6 b27 b43 b76 b74

theorem d18920 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u8x2 (d18728 v h) (neg2 b2) (neg2 b26) b189 b43 b153 b25 b106
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b115 : ¬ v 115 := u11x0 (d18917 v h) b80 b34 (neg2 b75) (neg2 b2) b189 (neg2 b33) b3 b25 b101 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u12x0 (d18919 v h) b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) b76 (neg2 b158) b101 b74
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b107 : v 107 := u4x1 (d17358 v h) b106 (neg2 b85) b43
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u6x5 (d15295 v h) b80 (neg2 b107) b77 b27 (neg2 b5)
  have b42 : ¬ v 42 := u4x2 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b47)
  have b230 : ¬ v 230 := u5x4 h.g35.c4517 b18 b34 (neg2 b158) b50
  exact u13x13 (d18770 v h) b42 b230 b34 b27 b6 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18

theorem d18921 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 2 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d18923 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 17 ∨ ¬ v 83 ∨ v 34 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 69 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d18924 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u8x2 (d18728 v h) (neg2 b2) (neg2 b26) b189 b43 b153 b25 b106
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b80 : v 80 := u8x0 (d18920 v h) (neg2 b26) (neg2 b5) b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b72 : v 72 := u8x0 (d18923 v h) (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b69 b18
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b4 : ¬ v 4 := u6x0 (d18921 v h) (neg2 b8) (neg2 b10) (neg2 b2) b189 b153
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b154 : v 154 := u12x0 (d18919 v h) b157 b156 b27 (neg2 b26) b43 (neg2 b2) (neg2 b5) b76 (neg2 b158) b101 b74
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b199 : v 199 := u13x0 (d18706 v h) (neg2 b5) b4 b34 (neg2 b26) (neg2 b2) b27 b43 b81 b76 b3 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b47)
  have b122 : ¬ v 122 := u11x2 (d18702 v h) b42 b157 (neg2 b26) (neg2 b2) b27 b43 b76 (neg2 b158) b74 b18
  have b6 : ¬ v 6 := u15x5 (d18709 v h) (neg2 b5) b230 b122 (neg2 b26) (neg2 b2) b27 b189 b43 b81 b76 b3 b25 b74 b18
  exact u5x5 h.g37.c4712 b6 b122 b43 (neg2 b199) b230

theorem d18925 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 27 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u7x0 (d18924 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u11x1 (d18876 v h) b27 b80 b43 (neg2 b2) b26 b76 b3 b25 b74 b18
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d18926 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b26 : ¬ v 26 := u7x0 (d18924 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u8x0 (d18925 v h) b27 (neg2 b5) b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b6 : ¬ v 6 := u6x3 (d13014 v h) b78 b25 (neg2 b115) (neg2 b70) (neg2 b5)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b118 : v 118 := u11x5 (d18691 v h) b26 (neg2 b2) b6 b27 b43 b76 b3 b25 b74 b18
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3463 (neg2 b81) b34
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : ¬ v 42 := u4x2 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b47)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d18927 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b27 : v 27 := u7x0 (d18926 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b6 : ¬ v 6 := u11x2 (d18753 v h) (neg2 b5) (neg2 b2) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u7x0 (d18924 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u12x0 (d18737 v h) b34 (neg2 b2) b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b154 : ¬ v 154 := u12x0 (d18739 v h) (neg2 b5) b34 b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18928 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b189 : ¬ v 189 := u7x0 (d18878 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18906 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b43 : ¬ v 43 := u7x0 (d18913 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b26 : ¬ v 26 := u7x0 (d18924 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : v 27 := u7x0 (d18926 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b6 : ¬ v 6 := u11x2 (d18753 v h) (neg2 b5) (neg2 b2) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b81 : v 81 := u10x4 (d18747 v h) b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b34 : v 34 := u7x0 (d18927 v h) (neg2 b5) b76 b3 b25 b74 b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b39 : v 39 := u5x3 h.g16.c1957 b35 (neg2 b81) b74 b76
  have b75 : v 75 := u5x3 h.g16.c1951 b35 (neg2 b81) b74 b76
  have b107 : v 107 := u4x1 (d17359 v h) b106 (neg2 b81) b35
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b52 : ¬ v 52 := u8x0 (d12643 v h) b72 (neg2 b22) b69 b71 (neg2 b7) (neg2 b20) (neg2 b2)
  have b19 : ¬ v 19 := u4x2 h.g0.c42 (neg2 b5) (neg2 b7) (neg2 b20)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b55 : v 55 := u5x3 h.g20.c2661 b52 b77 b78 b80
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b49 : ¬ v 49 := u4x2 h.g7.c650 (neg2 b33) (neg2 b39) (neg2 b55)
  have b235 : ¬ v 235 := u5x2 (d17278 v h) (neg2 b81) b35 b233 b234
  have b17 : ¬ v 17 := u4x0 h.g4.c397 (neg2 b22) (neg2 b33) (neg2 b38)
  exact u4x4 (d7999 v h) b49 b235 b17 b163

theorem d18929 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 26 ∨ ¬ v 41 ∨ v 2 ∨ ¬ v 75 ∨ v 67 ∨ ¬ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b34 : v 34 := u8x3 (d18923 v h) b72 (neg2 b17) (neg2 b83) (neg2 b75) (neg2 b33) b69 b18
  exact u8x8 (d18903 v h) (neg2 b41) (neg2 b17) b72 b71 (neg2 b34) (neg2 b33) b69 b18

theorem d18930 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 41 ∨ v 2 ∨ ¬ v 107 ∨ ¬ v 33 ∨ v 76 ∨ v 266 ∨ v 153 ∨ v 77 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b17 : ¬ v 17 := u6x2 (d15645 v h) (neg2 b41) b80 (neg2 b33) b79 b77
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b34 : ¬ v 34 := u7x3 (d18566 v h) (neg2 b50) (neg2 b31) b73 (neg2 b26) b74 b76
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d18931 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 2 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : v 6 := u5x4 (d18515 v h) b5 b43 b266 b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u11x0 (d18929 v h) (neg2 b26) (neg2 b41) b2 (neg2 b75) b67 (neg2 b33) b3 b25 (neg2 b70) b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b27 : v 27 := u13x0 (d18930 v h) b80 (neg2 b26) (neg2 b50) (neg2 b41) b2 (neg2 b107) (neg2 b33) b76 b266 b153 b77 b74
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d18932 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 29 ∨ v 26 ∨ ¬ v 6 ∨ ¬ v 41 ∨ v 2 ∨ v 156 ∨ ¬ v 199 ∨ ¬ v 75 ∨ v 67 ∨ v 5 ∨ ¬ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b80 : v 80 := u6x1 (d15645 v h) (neg2 b41) (neg2 b17) (neg2 b33) b79 b77
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u8x7 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b196 : v 196 := u5x1 (d17224 v h) b5 (neg2 b199) b198 b197
  exact u3x3 h.g28.c3737 (neg2 b196) (neg2 b86) b43

theorem d18933 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b6 : v 6 := u5x4 (d18515 v h) b5 b43 b266 b2
  have b26 : ¬ v 26 := u7x0 (d18931 v h) b2 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b115 : ¬ v 115 := u15x0 (d18932 v h) (neg2 b29) b26 (neg2 b6) (neg2 b41) b2 b156 (neg2 b199) (neg2 b75) b67 b5 (neg2 b33) b3 b25 (neg2 b70)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b27 : ¬ v 27 := u8x7 (d12505 v h) b68 (neg2 b6) (neg2 b29) (neg2 b70) b67 (neg2 b35) b66
  exact u8x8 (d18718 v h) b80 b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106

theorem d18934 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 17 ∨ v 71 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 35 ∨ ¬ v 13 ∨ v 127 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b230 : ¬ v 230 := u6x2 (d13258 v h) b18 b281 b283 (neg2 b73) (neg2 b158)
  have b244 : v 244 := u5x0 (d16922 v h) (neg2 b73) b282 b283 b281
  have b235 : ¬ v 235 := u6x1 (d16926 v h) b19 (neg2 b73) b282 b283 b281
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b42 : ¬ v 42 := u8x0 (d18547 v h) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b6 : v 6 := u11x2 (d18767 v h) (neg2 b13) b27 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18
  have b37 : v 37 := u5x1 h.g40.c5159 b9 b153 b53 (neg2 b244)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u3x3 (d16875 v h) (neg2 b72) b3 b10

theorem d18935 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 26 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b27 : v 27 := u13x0 (d18934 v h) (neg2 b17) b71 (neg2 b26) (neg2 b2) (neg2 b35) (neg2 b13) b127 (neg2 b33) b76 b3 b74 b18
  have b189 : v 189 := u8x5 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) (neg2 b27) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b72 : v 72 := u8x0 (d18923 v h) (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b69 b18
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d18936 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 10 ∨ v 80 ∨ ¬ v 116 ∨ v 31 ∨ ¬ v 26 ∨ ¬ v 107 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 158 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d18937 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b115 : ¬ v 115 := u7x0 (d18935 v h) (neg2 b26) b76 b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b27 : v 27 := u13x0 (d18936 v h) (neg2 b10) b80 (neg2 b116) b31 (neg2 b26) (neg2 b107) (neg2 b33) b76 (neg2 b158) b77 b74 b18
  have b189 : v 189 := u8x5 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) (neg2 b27) (neg2 b2)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1868 b34 b69 b38 (neg2 b84)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  exact u12x12 (d18918 v h) (neg2 b41) (neg2 b8) (neg2 b10) (neg2 b39) (neg2 b17) (neg2 b22) b80 b43 (neg2 b33) b76 b77 b74

theorem d18938 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 80 ∨ ¬ v 17 ∨ v 26 ∨ ¬ v 2 ∨ v 5 ∨ ¬ v 33 ∨ v 76 ∨ v 3 ∨ v 369 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b235 : ¬ v 235 := u6x1 (d17078 v h) b27 b371 b369 (neg2 b80) b370
  have b230 : ¬ v 230 := u6x1 (d17082 v h) b26 b371 b369 (neg2 b80) b370
  have b196 : v 196 := u5x1 (d17224 v h) b5 (neg2 b199) b198 b197
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g28.c3737 (neg2 b196) b43
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b163 : ¬ v 163 := u5x1 (d17168 v h) b5 b161 b162 b160
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d18939 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 30 ∨ v 157 ∨ ¬ v 17 ∨ ¬ v 115 ∨ v 156 ∨ ¬ v 199 ∨ v 5 ∨ ¬ v 33 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b41 : ¬ v 41 := u4x2 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b72 : v 72 := u8x0 (d18853 v h) b38 b46 b71 (neg2 b83) (neg2 b35) (neg2 b43) b69
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b42 : v 42 := u6x0 (d16828 v h) b85 b69 b87 b46 b71
  have b6 : v 6 := u7x0 (d18854 v h) (neg2 b72) (neg2 b17) (neg2 b115) (neg2 b199) b5 (neg2 b70)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d18940 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 115 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b26 : ¬ v 26 := u6x0 (d18937 v h) b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b27 : v 27 := u12x0 (d18938 v h) (neg2 b80) (neg2 b17) b26 (neg2 b2) b5 (neg2 b33) b76 b3 b369 b74 b18
  have b43 : ¬ v 43 := u12x0 (d18939 v h) (neg2 b27) (neg2 b30) b157 (neg2 b17) (neg2 b115) b156 (neg2 b199) b5 (neg2 b33) b3 (neg2 b70)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b72 : v 72 := u8x2 (d18903 v h) (neg2 b41) (neg2 b17) b71 (neg2 b34) (neg2 b33) b69 b18
  have b6 : v 6 := u11x0 (d18780 v h) b19 (neg2 b41) (neg2 b199) (neg2 b107) b5 b42 (neg2 b17) b69 (neg2 b70) b18
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b189 : v 189 := u11x4 (d18752 v h) (neg2 b34) (neg2 b2) (neg2 b6) (neg2 b27) b43 b76 b3 b25 b74 b18
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b240 : ¬ v 240 := u6x0 (d17079 v h) b28 b371 b369 (neg2 b80) b370
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d18941 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 115 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b26 : ¬ v 26 := u6x0 (d18937 v h) b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b27 : v 27 := u12x0 (d18938 v h) (neg2 b80) (neg2 b17) b26 (neg2 b2) b5 (neg2 b33) b76 b3 b369 b74 b18
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b34 : ¬ v 34 := u8x0 (d18940 v h) (neg2 b41) (neg2 b115) b76 b3 b25 b74 b18
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b20 : v 20 := u5x0 h.g13.c1438 b77 b78 b79 b24
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d18942 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u6x0 (d18937 v h) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b33 : v 33 := u6x0 (d18855 v h) b76 b3 b25 b74 b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b27 : v 27 := u12x0 (d18938 v h) (neg2 b80) (neg2 b17) b26 (neg2 b2) b5 (neg2 b33) b76 b3 b369 b74 b18
  have b43 : ¬ v 43 := u12x0 (d18939 v h) (neg2 b27) (neg2 b30) b157 (neg2 b17) (neg2 b115) b156 (neg2 b199) b5 (neg2 b33) b3 (neg2 b70)
  have b41 : ¬ v 41 := u7x0 (d18941 v h) (neg2 b115) b76 b3 b25 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b337 : v 337 := u6x2 (d17026 v h) (neg2 b230) b18 b338 b339 (neg2 b75)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b189 : ¬ v 189 := u4x3 (d17600 v h) b25 b270 b272
  have b122 : ¬ v 122 := u3x1 h.g51.c7061 (neg2 b337) b18
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b8 : ¬ v 8 := u7x1 (d16690 v h) (neg2 b4) b189 b153 (neg2 b2) b59 (neg2 b6)
  have b34 : ¬ v 34 := u6x2 (d17395 v h) (neg2 b4) (neg2 b2) (neg2 b6) b153 b189
  have b72 : ¬ v 72 := u5x4 h.g11.c1202 b8 b77 (neg2 b70) b79
  exact u8x8 (d18923 v h) b72 (neg2 b17) (neg2 b83) b34 (neg2 b75) (neg2 b33) b69 b18

theorem d18943 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u6x0 (d18928 v h) b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b2 : v 2 := u6x0 (d18933 v h) b76 b3 b25 b74 b18
  have b26 : ¬ v 26 := u6x0 (d18937 v h) b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b115 : ¬ v 115 := u6x0 (d18942 v h) b76 b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b34 : ¬ v 34 := u9x3 (d18750 v h) b80 (neg2 b13) b127 b78 (neg2 b2) (neg2 b158) b77 b18
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1868 b34 b69 b38 (neg2 b84)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b6 : v 6 := u3x2 h.g22.c3145 (neg2 b107) (neg2 b71)
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b87 : ¬ v 87 := u7x0 (d12471 v h) (neg2 b8) (neg2 b6) (neg2 b107) b78 b80 b77
  have b12 : ¬ v 12 := u4x1 h.g2.c216 (neg2 b8) (neg2 b20) (neg2 b22)
  have b66 : v 66 := u9x1 (d17545 v h) b68 b67 b25 (neg2 b27) (neg2 b35) (neg2 b6) (neg2 b70) (neg2 b79)
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b11 : v 11 := u6x0 (d11494 v h) b210 b174 b246 (neg2 b84) b38
  have b235 : ¬ v 235 := u5x1 (d16961 v h) b5 (neg2 b66) b302 b303
  have b248 : v 248 := u4x0 (d16957 v h) (neg2 b66) b302 b303
  have b7 : ¬ v 7 := u4x0 h.g0.c48 (neg2 b11) (neg2 b20) (neg2 b22)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b46 : v 46 := u5x2 h.g42.c5577 b12 b38 b194 (neg2 b248)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u5x0 (d16960 v h) b7 (neg2 b66) b302 b303
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  exact u5x5 h.g43.c6015 b31 b132 b47 b55 b240

theorem d18944 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 46 ∨ ¬ v 43 ∨ ¬ v 8 ∨ v 80 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 66 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b68 : v 68 := u8x0 (d12581 v h) (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b188 : ¬ v 188 := u2x1 (d16352 v h) (neg2 b68)
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b37 : ¬ v 37 := u12x5 (d18830 v h) b46 b71 (neg2 b8) b79 b80 b42 (neg2 b5) b189 (neg2 b43) b3 b77
  have b40 : ¬ v 40 := u4x1 h.g7.c638 (neg2 b36) (neg2 b44) (neg2 b48)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d18945 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 80 ∨ v 79 ∨ v 154 ∨ v 157 ∨ ¬ v 158 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  exact u6x6 (d18731 v h) (neg2 b86) b80 (neg2 b4) b79 b77 b101

theorem d18946 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 11 ∨ ¬ v 34 ∨ ¬ v 8 ∨ v 80 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 66 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b46 : v 46 := u12x1 (d18944 v h) (neg2 b34) (neg2 b43) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d18947 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b68 : v 68 := u8x0 (d12581 v h) (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b43 : ¬ v 43 := u12x0 (d18946 v h) (neg2 b11) (neg2 b34) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b235 : v 235 := u12x1 (d18472 v h) (neg2 b87) b126 b198 (neg2 b158) b43 (neg2 b73) b124 b196 b19 b81 b18
  exact u5x5 (d17276 v h) b19 (neg2 b73) (neg2 b235) b233 b234

theorem d18948 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ v 46 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 79 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b42)
  exact u5x5 h.g18.c2350 b44 b77 b46 b79 b48

theorem d18949 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 8 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 87 ∨ v 4 ∨ ¬ v 11 ∨ ¬ v 9 ∨ ¬ v 40 ∨ v 189 ∨ v 71 ∨ v 79 ∨ v 2 ∨ v 229 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b42 : ¬ v 42 := u7x0 (d18948 v h) (neg2 b36) b46 (neg2 b40) (neg2 b34) b79 b77
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18950 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u12x0 (d18947 v h) b33 (neg2 b5) b27 (neg2 b26) (neg2 b115) b2 (neg2 b76) b3 b25 b106 b18
  have b189 : ¬ v 189 := u5x1 (d18764 v h) (neg2 b80) b33 b3 b25
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u5x2 (d14363 v h) b3 b2 (neg2 b68) (neg2 b11)
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b17 : v 17 := u5x0 h.g12.c1329 b21 b66 b67 (neg2 b76)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b10 : ¬ v 10 := u19x0 (d18949 v h) (neg2 b8) b46 (neg2 b41) (neg2 b17) (neg2 b87) b4 (neg2 b11) (neg2 b9) (neg2 b40) b189 b71 b79 b2 b229 b3 b77 (neg2 b70) b18
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d18951 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 43 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 22 ∨ v 71 ∨ ¬ v 83 ∨ v 69 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : ¬ v 35 := u4x1 h.g7.c618 (neg2 b33) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b40 : v 40 := u5x4 h.g16.c1983 b35 b37 b74 (neg2 b83)
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  exact u4x4 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41) (neg2 b48)

theorem d18952 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ v 157 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d18953 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 87 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 22 ∨ v 71 ∨ ¬ v 83 ∨ v 2 ∨ v 193 ∨ v 229 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b43 : ¬ v 43 := u11x2 (d18951 v h) (neg2 b41) (neg2 b17) b37 (neg2 b34) (neg2 b33) (neg2 b22) b71 (neg2 b83) b69 b74
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b40 : ¬ v 40 := u4x1 h.g7.c623 (neg2 b33) (neg2 b41) (neg2 b48)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b36 : v 36 := u5x0 h.g17.c2082 b37 b38 (neg2 b83) b40
  have b35 : v 35 := u5x0 h.g16.c1983 b37 b74 (neg2 b83) b40
  have b6 : v 6 := u5x0 h.g36.c4709 b122 b43 b194 b230
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d18956 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b29 : ¬ v 29 := u8x1 (d18952 v h) b156 (neg2 b26) (neg2 b115) b2 b157 b3 (neg2 b70)
  exact u5x5 h.g13.c1572 b25 b29 b66 b67 b68

theorem d18957 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b156 : v 156 := u8x0 (d18956 v h) (neg2 b26) (neg2 b115) b2 b157 b3 b25 (neg2 b70)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b33 : ¬ v 33 := u17x6 (d18953 v h) (neg2 b34) (neg2 b8) (neg2 b17) (neg2 b41) (neg2 b87) (neg2 b29) (neg2 b26) (neg2 b22) b71 (neg2 b83) b2 b193 b229 b3 b74 b18
  have b27 : v 27 := u11x2 (d18950 v h) b33 (neg2 b5) (neg2 b26) (neg2 b115) b2 (neg2 b76) b3 b25 b106 b18
  have b189 : ¬ v 189 := u5x1 (d18764 v h) (neg2 b80) b33 b3 b25
  exact u7x7 (d18887 v h) (neg2 b27) (neg2 b34) (neg2 b26) b189 (neg2 b5) b153 b25

theorem d18958 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 115 ∨ v 2 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : v 156 := u8x0 (d18956 v h) (neg2 b26) (neg2 b115) b2 b157 b3 b25 (neg2 b70)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b80 : ¬ v 80 := u8x0 (d18957 v h) (neg2 b26) (neg2 b115) b2 b3 b25 b74 b18
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b27 : v 27 := u11x2 (d18950 v h) b33 (neg2 b5) (neg2 b26) (neg2 b115) b2 (neg2 b76) b3 b25 b106 b18
  have b68 : v 68 := u8x0 (d12581 v h) (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b189 : v 189 := u7x3 (d18887 v h) (neg2 b27) (neg2 b34) (neg2 b26) (neg2 b5) b153 b25
  have b188 : ¬ v 188 := u2x1 (d16352 v h) (neg2 b68)
  exact u4x4 (d17217 v h) b3 b188 b187 (neg2 b189)

theorem d18959 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 2 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b26 : ¬ v 26 := u7x0 (d18958 v h) (neg2 b115) b2 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : ¬ v 21 := u4x0 h.g4.c387 (neg2 b22) (neg2 b29) (neg2 b30)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u6x0 (d18890 v h) b156 b71 b2 b3 (neg2 b70)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b244 : ¬ v 244 := u5x2 (d17294 v h) b45 (neg2 b86) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17246 v h) b45 (neg2 b86) b207 b206
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d18960 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 34 ∨ v 33 ∨ ¬ v 26 ∨ v 68 ∨ v 66 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d18961 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 188 ∨ v 33 ∨ ¬ v 26 ∨ v 80 ∨ v 68 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : v 67 := u7x0 (d18960 v h) (neg2 b34) b33 (neg2 b26) b68 b66 b25
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b79 : v 79 := u8x2 (d18945 v h) b156 b80 b154 b157 (neg2 b158) b77 b101
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  exact u9x9 (d18074 v h) b2 b157 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189

theorem d18962 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 17 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b34 : ¬ v 34 := u11x0 (d18961 v h) b188 b33 (neg2 b26) b80 b68 b2 b157 b3 b25 b101
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b49 : v 49 := u5x0 h.g19.c2469 b53 b66 (neg2 b91) b68
  exact u13x13 (d18860 v h) b34 (neg2 b49) b72 b68 (neg2 b84) (neg2 b29) (neg2 b41) b2 (neg2 b26) (neg2 b17) b3 (neg2 b70) b18

theorem d18963 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 72 ∨ v 68 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b41 : ¬ v 41 := u8x0 (d18903 v h) (neg2 b17) b72 b71 (neg2 b34) (neg2 b33) b69 b18
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d18964 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 17 ∨ v 72 ∨ v 68 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : v 67 := u13x0 (d18963 v h) (neg2 b34) (neg2 b33) (neg2 b26) (neg2 b17) b72 b68 b2 b157 b3 b25 (neg2 b70) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b79 : v 79 := u8x2 (d18945 v h) b156 b80 b154 b157 (neg2 b158) b77 b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b41 : ¬ v 41 := u4x2 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b47 : v 47 := u5x3 h.g17.c2147 b41 b45 b66 b68
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  exact u4x4 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42) (neg2 b47)

theorem d18965 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 116 ∨ v 2 ∨ v 157 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : v 33 := u13x0 (d18962 v h) (neg2 b26) b80 (neg2 b17) b72 b68 (neg2 b84) b2 b157 b3 b25 b101 b18
  have b34 : ¬ v 34 := u13x0 (d18964 v h) (neg2 b33) (neg2 b26) b80 (neg2 b17) b72 b68 b2 b157 b3 b25 b101 b18
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b194 : ¬ v 194 := u5x3 h.g34.c4423 b2 b34 b153 b225
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b49 : ¬ v 49 := u13x1 (d18860 v h) b34 b72 b68 (neg2 b84) (neg2 b29) (neg2 b41) b2 (neg2 b26) (neg2 b17) b3 (neg2 b70) b18
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d18966 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 4 ∨ ¬ v 30 ∨ ¬ v 79 ∨ ¬ v 29 ∨ v 72 ∨ v 68 ∨ ¬ v 84 ∨ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b189 : ¬ v 189 := u5x1 (d18765 v h) (neg2 b79) b33 b3 b25
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b37 : v 37 := u9x0 (d18821 v h) (neg2 b30) b72 (neg2 b84) (neg2 b29) b2 b189 b33 b153
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1087 b3 b10 b66 b68
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b21 : ¬ v 21 := u4x0 h.g4.c387 (neg2 b22) (neg2 b29) (neg2 b30)
  exact u8x8 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)

theorem d18967 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 41 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 68 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d18968 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 206 ∨ v 242 ∨ v 170 ∨ v 134 ∨ v 9 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 2 ∨ ¬ v 76 ∨ v 153 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b275 : ¬ v 275 := u7x0 (d14345 v h) b9 (neg2 b10) b225 b153 b2 (neg2 b4)
  have b244 : ¬ v 244 := u5x2 (d17294 v h) b45 (neg2 b86) b243 b242
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d18969 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ ¬ v 30 ∨ ¬ v 29 ∨ ¬ v 17 ∨ v 72 ∨ v 68 ∨ v 2 ∨ ¬ v 76 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b67 : v 67 := u8x0 (d18967 v h) b41 (neg2 b42) (neg2 b86) (neg2 b4) b68 b3 (neg2 b70)
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b21 : v 21 := u13x0 (d18968 v h) b206 b242 b170 b134 b9 (neg2 b42) (neg2 b86) (neg2 b4) b2 (neg2 b76) b153 (neg2 b70)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d18970 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b115 : ¬ v 115 := u6x0 (d18959 v h) b2 b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b26 : ¬ v 26 := u9x0 (d18965 v h) (neg2 b17) (neg2 b116) b2 b157 b3 b25 b101 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b33 : v 33 := u14x0 (d18966 v h) (neg2 b4) (neg2 b30) (neg2 b79) (neg2 b29) b72 b68 (neg2 b84) b2 (neg2 b76) b3 b25 (neg2 b70) b18
  have b41 : v 41 := u14x0 (d18969 v h) (neg2 b33) (neg2 b42) (neg2 b86) (neg2 b4) (neg2 b30) (neg2 b29) (neg2 b17) b72 b68 b2 (neg2 b76) b3 (neg2 b70)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b50)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d18971 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 189 ∨ v 67 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u7x0 (d9232 v h) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)
  have b30 : ¬ v 30 := u7x0 (d9148 v h) b189 (neg2 b34) b225 b153 (neg2 b26) (neg2 b2)
  exact u5x5 h.g14.c1591 b25 b29 b30 b67 (neg2 b80)

theorem d18972 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 46 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 156 ∨ v 79 ∨ v 67 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 76 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  have b44 : v 44 := u5x0 h.g19.c2404 b45 b46 b79 b48
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  exact u3x3 h.g22.c3170 (neg2 b110) (neg2 b70) b8

theorem d18973 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c528 (neg2 b29) (neg2 b31) (neg2 b37)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18974 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 31 ∨ v 189 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u5x0 h.g14.c1687 b73 b74 b31 (neg2 b80)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  exact u8x8 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b27) (neg2 b2)

theorem d18975 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 154 ∨ ¬ v 17 ∨ ¬ v 29 ∨ v 156 ∨ ¬ v 22 ∨ v 79 ∨ v 67 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 76 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u14x14 (d18972 v h) b154 b46 (neg2 b17) (neg2 b41) (neg2 b29) b156 b79 b67 (neg2 b26) (neg2 b2) b157 (neg2 b76) b3 b101

theorem d18976 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 189 ∨ ¬ v 80 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u11x0 (d18974 v h) b31 b189 b67 (neg2 b83) (neg2 b80) (neg2 b26) (neg2 b2) b153 b25 b74
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b41 : ¬ v 41 := u14x0 (d18975 v h) b154 (neg2 b17) (neg2 b29) b156 (neg2 b22) b79 b67 (neg2 b26) (neg2 b2) b157 (neg2 b76) b3 b101
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  exact u5x5 h.g17.c2152 b41 b45 (neg2 b86) b67 b48

theorem d18977 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : ¬ v 29 := u8x0 (d18976 v h) b189 (neg2 b80) (neg2 b26) b3 b25 b74 b18
  have b78 : ¬ v 78 := u5x2 h.g14.c1582 b25 b29 b67 (neg2 b80)
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b27 : ¬ v 27 := u8x6 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b2)
  have b31 : v 31 := u5x3 h.g15.c1741 b27 b29 b74 (neg2 b80)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18978 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 49 ∨ ¬ v 91 ∨ ¬ v 33 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  exact u4x4 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49) (neg2 b50)

theorem d18979 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 9 ∨ ¬ v 29 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 363 ∨ v 307 ∨ v 71 ∨ ¬ v 26 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b72 : v 72 := u5x4 h.g19.c2511 b50 b69 b54 b71
  have b56 : v 56 := u5x4 h.g19.c2513 b50 b69 b54 b71
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b16 : ¬ v 16 := u4x1 h.g4.c333 (neg2 b10) (neg2 b53) (neg2 b56)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b364 : v 364 := u6x3 (d17066 v h) b4 (neg2 b158) (neg2 b72) b363 b361
  have b256 : ¬ v 256 := u3x1 h.g49.c6825 (neg2 b308) b16
  exact u2x2 h.g54.c7282 (neg2 b364) b256

theorem d18980 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b189 : v 189 := u7x0 (d18977 v h) (neg2 b80) (neg2 b26) b3 b25 b74 b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b11 : v 11 := u5x0 h.g41.c5483 b38 b153 b54 b225
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b29 : v 29 := u5x1 h.g14.c1591 b25 b30 b67 (neg2 b80)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b34 : ¬ v 34 := u12x0 (d18979 v h) b9 (neg2 b29) b54 (neg2 b49) (neg2 b33) b363 b307 b71 (neg2 b26) b3 (neg2 b70)
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b56 : ¬ v 56 := u4x3 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b50 : v 50 := u5x0 h.g19.c2516 b69 b54 (neg2 b91) b56
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g7.c623 (neg2 b33) (neg2 b40) (neg2 b41)
  exact u5x5 h.g17.c2188 b42 b69 b46 b71 b48

theorem d18981 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 115 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b154 : v 154 := u8x3 (d18945 v h) b156 b80 b79 b157 (neg2 b158) b77 b101
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b27 : ¬ v 27 := u8x6 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b2)
  have b32 : v 32 := u5x4 h.g14.c1688 b27 b73 b74 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c529 (neg2 b29) (neg2 b32) (neg2 b37)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18982 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b189 : v 189 := u8x0 (d18981 v h) (neg2 b115) (neg2 b29) (neg2 b26) b3 b25 b74 b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b72 : ¬ v 72 := u3x1 h.g28.c3683 (neg2 b188) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b204 : v 204 := u5x3 h.g42.c5685 b30 b132 b46 (neg2 b248)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  exact u5x5 h.g38.c4911 b7 b36 b153 (neg2 b204) b225

theorem d18983 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 41 ∨ v 189 ∨ v 4 ∨ ¬ v 17 ∨ v 72 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 153 ∨ v 69 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : v 44 := u5x0 h.g18.c2351 b77 b46 (neg2 b87) b80
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b15 : ¬ v 15 := u4x1 h.g1.c125 (neg2 b2) (neg2 b42) (neg2 b48)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  exact u4x4 h.g7.c638 (neg2 b36) (neg2 b40) (neg2 b44) (neg2 b48)

theorem d18985 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 189 ∨ v 67 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u8x4 (d17989 v h) (neg2 b26) b25 b67 b153 b189 (neg2 b27) (neg2 b2)
  exact u5x5 h.g36.c4664 b5 b35 b153 b189 b225

theorem d18986 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c529 (neg2 b29) (neg2 b32) (neg2 b37)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18987 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 243 ∨ v 207 ∨ v 41 ∨ ¬ v 87 ∨ ¬ v 73 ∨ v 67 ∨ v 68 ∨ v 9 ∨ v 282 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  have b206 : ¬ v 206 := u3x0 h.g29.c3803 (neg2 b87) b45
  have b242 : ¬ v 242 := u3x0 h.g32.c4035 (neg2 b87) b45
  have b244 : ¬ v 244 := u5x2 (d17290 v h) (neg2 b66) b9 b243 b242
  have b208 : ¬ v 208 := u5x2 (d17242 v h) (neg2 b66) b9 b207 b206
  have b283 : v 283 := u5x3 (d16922 v h) b244 (neg2 b73) b282 b281
  exact u2x2 h.g46.c6611 (neg2 b283) b208

theorem d18988 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 67 ∨ ¬ v 17 ∨ v 72 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : ¬ v 41 := u16x1 (d18983 v h) (neg2 b156) b189 b4 (neg2 b17) b72 (neg2 b29) b80 (neg2 b26) (neg2 b2) (neg2 b76) b153 b69 b77 b74 b18
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b45 : v 45 := u10x0 (d18987 v h) b243 b207 b41 (neg2 b87) (neg2 b73) b67 b68 b9 b282
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d18989 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b115 : ¬ v 115 := u8x0 (d18982 v h) (neg2 b29) b33 (neg2 b26) b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b189 : v 189 := u11x0 (d18988 v h) b67 (neg2 b17) b72 b68 (neg2 b29) (neg2 b26) b3 b25 b74 b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b71 : ¬ v 71 := u3x1 h.g28.c3675 (neg2 b187) b3
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b204 : v 204 := u5x3 h.g42.c5685 b30 b132 b46 (neg2 b248)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  exact u5x5 h.g38.c4911 b7 b36 b153 (neg2 b204) b225

theorem d18990 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 41 ∨ v 154 ∨ v 189 ∨ ¬ v 17 ∨ v 72 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 158 ∨ v 153 ∨ v 69 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  exact u16x16 (d18983 v h) (neg2 b156) (neg2 b41) b189 b4 (neg2 b17) b72 (neg2 b29) b80 (neg2 b26) (neg2 b2) (neg2 b76) b153 b69 b77 b74 b18

theorem d18991 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 37 ∨ v 34 ∨ v 206 ∨ v 242 ∨ v 170 ∨ v 134 ∨ v 72 ∨ v 68 ∨ ¬ v 76 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b21 : v 21 := u8x6 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 (neg2 b70)
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d18992 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 15 ∨ v 75 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g18.c2305 b43 b45 b74 b75 b48

theorem d18993 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 87 ∨ v 41 ∨ v 4 ∨ v 190 ∨ v 226 ∨ v 193 ∨ v 229 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d18994 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b115 : ¬ v 115 := u8x0 (d18982 v h) (neg2 b29) b33 (neg2 b26) b3 b25 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u8x0 (d18989 v h) (neg2 b29) b33 (neg2 b26) b3 b25 b74 b18
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b10 : v 10 := u13x0 (d18991 v h) (neg2 b37) b34 b206 b242 b170 b134 b72 b68 (neg2 b76) b3 (neg2 b70) b18
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b41 : ¬ v 41 := u17x1 (d18990 v h) b4 b154 b189 (neg2 b17) b72 (neg2 b29) b80 (neg2 b26) (neg2 b2) (neg2 b76) (neg2 b158) b153 b69 b77 b74 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b42 : v 42 := u10x0 (d18993 v h) (neg2 b87) b41 b4 b190 b226 b193 b229 b3 (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b66 : v 66 := u5x2 h.g17.c2144 b41 b45 (neg2 b87) b68
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  exact u5x5 (d16815 v h) b219 b15 (neg2 b66) b183 b255

theorem d18995 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 189 ∨ v 68 ∨ ¬ v 67 ∨ v 29 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b66 : v 66 := u5x2 h.g13.c1578 b25 b29 b31 b68
  exact u5x5 (d16815 v h) b219 b15 (neg2 b66) b183 b255

theorem d18996 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u7x0 (d18994 v h) b33 (neg2 b26) b3 b25 b74 b18
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b75 : v 75 := u5x3 h.g15.c1736 b27 b29 b74 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1739 b27 b29 b74 b32
  have b31 : v 31 := u5x3 h.g15.c1742 b27 b29 b74 b32
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b154 : v 154 := u8x3 (d18945 v h) b156 b80 b79 b157 (neg2 b158) b77 b101
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g18.c2284 b43 (neg2 b85) b74 b47 b48

theorem d18997 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 189 ∨ v 67 ∨ v 29 ∨ v 112 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 153 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : v 30 := u5x2 h.g14.c1590 b25 b29 b67 b68
  have b78 : ¬ v 78 := u5x2 h.g14.c1581 b25 b29 b67 b68
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c531 (neg2 b30) (neg2 b32) (neg2 b38)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18998 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 79 ∨ ¬ v 115 ∨ v 80 ∨ v 157 ∨ ¬ v 158 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d18999 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 202 ∨ v 166 ∨ v 238 ∨ ¬ v 44 ∨ ¬ v 78 ∨ ¬ v 68 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inl z))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  exact u7x7 (d16844 v h) b7 (neg2 b68) (neg2 b78) b238 b202 b28 b166

theorem d19000 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 38 ∨ v 43 ∨ v 226 ∨ v 190 ∨ v 42 ∨ v 46 ∨ v 122 ∨ ¬ v 35 ∨ v 228 ∨ v 192 ∨ v 34 ∨ v 193 ∨ v 229 ∨ ¬ v 158 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b6 : v 6 := u8x5 (d18650 v h) b230 b42 b34 b122 (neg2 b158) b43 b18
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d19001 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : ¬ v 67 := u7x0 (d18996 v h) b33 (neg2 b26) b3 b25 b74 b18
  have b29 : ¬ v 29 := u7x0 (d18994 v h) b33 (neg2 b26) b3 b25 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b68 : v 68 := u10x0 (d18997 v h) b189 b67 b29 b112 (neg2 b26) (neg2 b2) b153 b25 b74
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b41 : v 41 := u8x0 (d18998 v h) b79 (neg2 b115) b80 b157 (neg2 b158) b77 b101
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b154 : v 154 := u8x3 (d18945 v h) b156 b80 b79 b157 (neg2 b158) b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b42 : ¬ v 42 := u9x0 (d18999 v h) b202 b166 b238 (neg2 b44) (neg2 b78) (neg2 b68) (neg2 b26) (neg2 b2)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b43 : ¬ v 43 := u4x2 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g7.c638 (neg2 b40) (neg2 b44) (neg2 b48)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b4 : v 4 := u17x0 (d19000 v h) (neg2 b38) b43 b226 b190 b42 b46 b122 (neg2 b35) b228 b192 b34 b193 b229 (neg2 b158) (neg2 b70) b18
  exact u6x6 (d18921 v h) (neg2 b4) (neg2 b8) (neg2 b10) (neg2 b2) b189 b153

theorem d19002 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b29 : ¬ v 29 := u7x0 (d18994 v h) b33 (neg2 b26) b3 b25 b74 b18
  have b189 : v 189 := u7x0 (d19001 v h) b33 (neg2 b26) b3 b25 b74 b18
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b8 : ¬ v 8 := u9x3 (d18787 v h) b29 (neg2 b2) (neg2 b26) b79 b80 (neg2 b189) b261 b25
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d19003 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b33 : v 33 := u6x0 (d19002 v h) (neg2 b26) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b115 : ¬ v 115 := u8x1 (d18981 v h) b189 (neg2 b29) (neg2 b26) b3 b25 b74 b18
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b67 : v 67 := u11x1 (d18988 v h) b189 (neg2 b17) b72 b68 (neg2 b29) (neg2 b26) b3 b25 b74 b18
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  exact u4x4 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d19004 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 67 ∨ ¬ v 189 ∨ v 292 ∨ v 112 ∨ ¬ v 2 ∨ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  exact u4x4 (d12032 v h) b7 (neg2 b67) b112 b110

theorem d19005 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 41 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 76 ∨ v 69 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b34 : ¬ v 34 := u8x4 (d18903 v h) (neg2 b41) (neg2 b17) b72 b71 (neg2 b33) b69 b18
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g15.c1862 b34 b69 b38 b71 (neg2 b84)

theorem d19006 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 189 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b41 : v 41 := u9x0 (d19004 v h) (neg2 b67) (neg2 b189) b292 b112 (neg2 b2) b3 b25 b101
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b71 : v 71 := u9x0 (d19005 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b33) (neg2 b76) b69 b18
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b4 : v 4 := u5x0 (d16636 v h) b154 b157 (neg2 b71) b3
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d19007 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 67 ∨ ¬ v 189 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 76 ∨ v 3 ∨ v 77 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b71 : v 71 := u9x0 (d19005 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b33) (neg2 b76) b69 b18
  have b154 : v 154 := u5x1 (d16636 v h) b4 b157 (neg2 b71) b3
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  exact u4x4 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d19008 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u6x0 (d19002 v h) (neg2 b26) b3 b25 b74 b18
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b189 : v 189 := u7x0 (d19003 v h) (neg2 b29) (neg2 b26) b3 b25 b74 b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b67 : ¬ v 67 := u12x0 (d19006 v h) (neg2 b189) (neg2 b29) (neg2 b33) b80 (neg2 b26) (neg2 b2) (neg2 b76) b3 b25 b106 b18
  have b116 : ¬ v 116 := u12x0 (d19007 v h) b67 (neg2 b189) (neg2 b29) (neg2 b33) b80 (neg2 b26) (neg2 b76) b3 b77 b106 b18
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b41 : v 41 := u8x0 (d18998 v h) b79 (neg2 b115) b80 b157 (neg2 b158) b77 b101
  exact u6x6 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b79 b77

theorem d19009 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 189 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u6x0 (d19008 v h) (neg2 b26) b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d19002 v h) (neg2 b26) b3 b25 b74 b18
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b75 : v 75 := u5x3 h.g15.c1736 b27 b29 b74 b32
  have b79 : ¬ v 79 := u5x3 h.g15.c1739 b27 b29 b74 b32
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b154 : v 154 := u8x3 (d18945 v h) b156 b80 b79 b157 (neg2 b158) b77 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d19010 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 33 ∨ v 80 ∨ v 157 ∨ ¬ v 158 ∨ v 25 ∨ v 101 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b41 : v 41 := u8x0 (d18998 v h) b79 (neg2 b115) b80 b157 (neg2 b158) b77 b101
  have b17 : ¬ v 17 := u6x2 (d15645 v h) (neg2 b41) b80 (neg2 b33) b79 b77
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d19011 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b33 : v 33 := u6x0 (d19002 v h) (neg2 b26) b3 b25 b74 b18
  have b115 : ¬ v 115 := u8x0 (d19010 v h) (neg2 b33) b80 b157 (neg2 b158) b25 b101 b106
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : ¬ v 29 := u6x0 (d19008 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b67 : ¬ v 67 := u7x0 (d19009 v h) b189 (neg2 b26) b3 b25 b74 b18
  exact u10x10 (d18997 v h) b68 b189 b67 b29 b112 (neg2 b26) (neg2 b2) b153 b25 b74

theorem d19012 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 67 ∨ ¬ v 189 ∨ v 112 ∨ ¬ v 2 ∨ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  exact u9x9 (d19004 v h) b41 (neg2 b67) (neg2 b189) b292 b112 (neg2 b2) b3 b25 b101

theorem d19013 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 189 ∨ ¬ v 17 ∨ v 29 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b41 : v 41 := u8x0 (d19012 v h) (neg2 b67) (neg2 b189) b112 (neg2 b2) b3 b25 b101
  have b79 : v 79 := u6x4 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b77
  have b66 : v 66 := u5x2 (d18730 v h) (neg2 b79) b29 b3 b25
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  exact u5x5 (d16815 v h) b219 b15 (neg2 b66) b183 b255

theorem d19014 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 30 ∨ v 67 ∨ ¬ v 189 ∨ v 68 ∨ ¬ v 26 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g6.c543 (neg2 b26) (neg2 b30) (neg2 b42)
  exact u5x5 h.g17.c2159 b41 b45 b46 b67 b68

theorem d19015 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 71 ∨ ¬ v 79 ∨ ¬ v 30 ∨ v 335 ∨ v 307 ∨ v 157 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b154 : v 154 := u5x1 (d16636 v h) b4 b157 (neg2 b71) b3
  have b336 : v 336 := u6x4 (d17016 v h) b4 (neg2 b158) (neg2 b71) b335 b333
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b12 : v 12 := u3x2 h.g51.c7056 (neg2 b336) (neg2 b248)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d19016 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b80 : ¬ v 80 := u6x0 (d18980 v h) (neg2 b26) b3 b25 b74 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b33 : v 33 := u6x0 (d19002 v h) (neg2 b26) b3 b25 b74 b18
  have b29 : ¬ v 29 := u6x0 (d19008 v h) (neg2 b26) b3 b25 b74 b18
  have b115 : ¬ v 115 := u8x0 (d19010 v h) (neg2 b33) b80 b157 (neg2 b158) b25 b101 b106
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b189 : v 189 := u6x0 (d19011 v h) (neg2 b26) b3 b25 b74 b18
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b67 : ¬ v 67 := u12x0 (d19013 v h) (neg2 b189) (neg2 b17) b29 (neg2 b33) b80 (neg2 b26) (neg2 b2) b3 b25 b101 b74
  have b66 : v 66 := u5x2 h.g13.c1572 b25 b29 b67 b68
  have b30 : v 30 := u5x2 h.g14.c1590 b25 b29 b67 b68
  have b78 : ¬ v 78 := u5x2 h.g14.c1581 b25 b29 b67 b68
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b41 : v 41 := u8x0 (d19014 v h) (neg2 b30) b67 (neg2 b189) b68 (neg2 b26) b3 b101
  have b71 : v 71 := u9x0 (d19005 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b33) (neg2 b76) b69 b18
  have b4 : v 4 := u10x0 (d19015 v h) (neg2 b71) (neg2 b79) (neg2 b30) b335 b307 b157 b3 b106 b18
  have b12 : ¬ v 12 := u4x1 h.g2.c235 (neg2 b4) (neg2 b26) (neg2 b30)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b38 : v 38 := u6x5 (d11494 v h) b11 b210 b174 b246 (neg2 b84)
  have b248 : v 248 := u4x0 (d16957 v h) (neg2 b66) b302 b303
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b247 : v 247 := u4x3 (d17296 v h) b11 (neg2 b248) b246
  exact u3x3 h.g32.c4065 (neg2 b247) (neg2 b76) b22

theorem d19017 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 156 ∨ ¬ v 7 ∨ v 80 ∨ v 78 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 158 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d19018 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 23 ∨ ¬ v 66 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b250 : ¬ v 250 := u3x0 h.g32.c4080 (neg2 b66) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3848 (neg2 b66) b13
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d19019 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 189 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d19016 v h) b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b154 : v 154 := u10x0 (d19017 v h) b156 (neg2 b7) b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b66 : v 66 := u5x2 (d18827 v h) b29 b110 b3 b25
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b39 : v 39 := u5x3 h.g16.c1931 b35 b73 b74 (neg2 b84)
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b23 : ¬ v 23 := u4x1 h.g5.c418 (neg2 b22) (neg2 b38) (neg2 b39)
  have b13 : v 13 := u4x0 (d19018 v h) b23 (neg2 b66) (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d19020 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 68 ∨ v 156 ∨ v 67 ∨ v 157 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u8x8 (d18967 v h) b67 b41 (neg2 b42) (neg2 b86) (neg2 b4) b68 b3 (neg2 b70)

theorem d19021 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 29 ∨ ¬ v 10 ∨ ¬ v 79 ∨ v 189 ∨ v 26 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b5 : ¬ v 5 := u8x1 (d18734 v h) (neg2 b29) b110 b26 (neg2 b27) b189 b3 b25
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b6 : ¬ v 6 := u4x0 h.g2.c239 (neg2 b10) (neg2 b27) (neg2 b29)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d19022 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ ¬ v 10 ∨ v 156 ∨ v 80 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 158 ∨ v 153 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b7 : ¬ v 7 := u10x2 (d19017 v h) b154 b156 b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  exact u4x4 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4) (neg2 b14)

theorem d19023 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 67 ∨ v 189 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b17 : v 17 := u3x2 h.g23.c3220 (neg2 b116) (neg2 b76)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b41 : v 41 := u7x0 (d19020 v h) b68 b156 b67 b157 b3 b101
  have b154 : v 154 := u12x0 (d19022 v h) (neg2 b10) b156 b80 b189 b78 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b29 : ¬ v 29 := u11x1 (d19021 v h) (neg2 b107) (neg2 b10) (neg2 b79) b189 b26 (neg2 b76) b3 b25 b106 b18
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1440 b77 b78 (neg2 b75) (neg2 b76)
  have b66 : v 66 := u5x2 (d18827 v h) b29 b110 b3 b25
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b13 : v 13 := u4x0 (d19018 v h) b23 (neg2 b66) (neg2 b76)
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b4 : ¬ v 4 := u6x0 (d18921 v h) (neg2 b8) (neg2 b10) (neg2 b2) b189 b153
  have b12 : ¬ v 12 := u4x1 h.g2.c216 (neg2 b8) (neg2 b20) (neg2 b22)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19024 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 10 ∨ ¬ v 29 ∨ v 156 ∨ ¬ v 112 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 20 ∨ v 67 ∨ v 189 ∨ ¬ v 2 ∨ v 157 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : v 112 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b68 : v 68 := u7x1 (d19020 v h) b41 b156 b67 b157 b3 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d19025 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ ¬ v 48 ∨ ¬ v 10 ∨ v 156 ∨ v 79 ∨ v 189 ∨ ¬ v 2 ∨ v 157 ∨ ¬ v 158 ∨ v 153 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  exact u4x4 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42) (neg2 b48)

theorem d19026 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 33 ∨ v 68 ∨ v 255 ∨ v 219 ∨ v 183 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 83 ∨ v 189 ∨ v 78 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d19027 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 4 ∨ v 68 ∨ ¬ v 85 ∨ v 255 ∨ v 219 ∨ v 183 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 12 ∨ ¬ v 29 ∨ ¬ v 17 ∨ v 228 ∨ v 120 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 20 ∨ v 71 ∨ v 79 ∨ ¬ v 83 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 121 ∨ v 229 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b15 : v 15 := u15x0 (d19026 v h) b33 b68 b255 b219 b183 (neg2 b29) (neg2 b30) (neg2 b22) (neg2 b20) b79 (neg2 b83) b189 b78 b153
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19028 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 20 ∨ v 79 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g7.c623 (neg2 b33) (neg2 b41) (neg2 b48)
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d19029 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 85 ∨ ¬ v 41 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 30 ∨ ¬ v 22 ∨ ¬ v 20 ∨ v 71 ∨ v 79 ∨ ¬ v 83 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 121 ∨ v 229 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b12 : ¬ v 12 := u4x1 h.g3.c247 (neg2 b10) (neg2 b29) (neg2 b30)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : v 15 := u15x0 (d19026 v h) b33 b68 b255 b219 b183 (neg2 b29) (neg2 b30) (neg2 b22) (neg2 b20) b79 (neg2 b83) b189 b78 b153
  have b4 : v 4 := u28x1 (d19027 v h) b33 b68 (neg2 b85) b255 b219 b183 (neg2 b48) (neg2 b41) b12 (neg2 b29) (neg2 b17) b228 b120 (neg2 b30) (neg2 b22) (neg2 b20) b71 b79 (neg2 b83) b189 b78 (neg2 b2) b121 b229 b3 (neg2 b70) b18
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b8 : ¬ v 8 := u6x1 (d18921 v h) (neg2 b4) (neg2 b10) (neg2 b2) b189 b153
  exact u5x5 h.g11.c1203 b8 b77 (neg2 b70) b79 b16

theorem d19030 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 71 ∨ v 79 ∨ ¬ v 83 ∨ ¬ v 80 ∨ v 67 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : ¬ v 21 := u4x0 h.g4.c387 (neg2 b22) (neg2 b29) (neg2 b30)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b10 : v 10 := u8x0 (d12992 v h) (neg2 b76) b206 b170 b242 b134 b21 (neg2 b70)
  have b41 : v 41 := u14x0 (d19024 v h) (neg2 b10) (neg2 b29) b156 (neg2 b112) (neg2 b30) (neg2 b22) (neg2 b20) b67 b189 (neg2 b2) b157 b3 b101
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b154 : v 154 := u12x0 (d19025 v h) (neg2 b48) (neg2 b10) b156 b79 b189 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b68 : v 68 := u21x0 (d19029 v h) (neg2 b85) (neg2 b41) (neg2 b10) (neg2 b29) (neg2 b17) (neg2 b30) (neg2 b22) (neg2 b20) b71 b79 (neg2 b83) b189 b78 (neg2 b2) b121 b229 b3 b77 (neg2 b70) b18
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b37 : ¬ v 37 := u4x2 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b38)
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b13 : ¬ v 13 := u4x1 h.g0.c80 (neg2 b9) (neg2 b29) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19031 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 156 ∨ v 79 ∨ v 67 ∨ v 78 ∨ ¬ v 2 ∨ v 157 ∨ v 3 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b68 : v 68 := u7x1 (d19020 v h) b41 b156 b67 b157 b3 b101
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  exact u5x5 h.g18.c2332 b44 b77 b78 b79 b48

theorem d19032 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u5x0 (d19016 v h) b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : v 2 := u5x0 (d18970 v h) b3 b25 b74 b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u6x0 (d19019 v h) b189 b3 b25 b74 b18
  have b80 : v 80 := u10x0 (d19023 v h) b67 b189 b26 (neg2 b2) (neg2 b76) b3 b25 b106 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b22 : v 22 := u5x2 h.g12.c1374 b18 b69 b71 (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b29 : ¬ v 29 := u17x0 (d19030 v h) (neg2 b17) (neg2 b30) (neg2 b35) b71 b79 (neg2 b83) (neg2 b80) b67 b189 b78 (neg2 b2) (neg2 b76) b3 b77 b74 b18
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b41 : v 41 := u10x0 (d19031 v h) b156 b79 b67 b78 (neg2 b2) b157 b3 b77 b101
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b15 : v 15 := u5x1 (d16815 v h) b219 (neg2 b66) b183 b255
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1202 b77 (neg2 b70) b79 (neg2 b72)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b4 : ¬ v 4 := u6x0 (d18921 v h) (neg2 b8) (neg2 b10) (neg2 b2) b189 b153
  have b12 : ¬ v 12 := u4x1 h.g2.c216 (neg2 b8) (neg2 b20) (neg2 b22)
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19034 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 189 ∨ v 78 ∨ ¬ v 76 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  exact u5x5 (d18764 v h) (neg2 b80) (neg2 b189) b33 b3 b25

theorem d19035 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b76 : v 76 := u5x0 (d18943 v h) b3 b25 b74 b18
  have b26 : ¬ v 26 := u5x0 (d19016 v h) b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b189 : v 189 := u5x0 (d19032 v h) b3 b25 b74 b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b79 : v 79 := u8x0 (d19034 v h) (neg2 b41) (neg2 b17) (neg2 b189) b78 (neg2 b76) b3 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b71 : v 71 := u9x0 (d19005 v h) (neg2 b41) b72 (neg2 b84) (neg2 b17) (neg2 b33) (neg2 b76) b69 b18
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b14 : ¬ v 14 := u4x1 h.g3.c245 (neg2 b8) (neg2 b28) (neg2 b31)
  have b12 : ¬ v 12 := u4x1 h.g3.c244 (neg2 b8) (neg2 b28) (neg2 b30)
  have b308 : ¬ v 308 := u3x0 h.g49.c6824 (neg2 b252) b14
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u5x5 (d16964 v h) b176 b308 b305 b307 (neg2 b70)

theorem d19036 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 180 ∨ ¬ v 73 ∨ v 214 ∨ v 250 ∨ v 142 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b144 : ¬ v 144 := u5x2 (d17149 v h) b23 (neg2 b73) b142 b143
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d19037 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 122 ∨ v 192 ∨ v 228 ∨ ¬ v 23 ∨ v 190 ∨ v 226 ∨ ¬ v 22 ∨ v 193 ∨ v 229 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u7x7 (d18448 v h) (neg2 b23) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)

theorem d19038 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 23 ∨ ¬ v 15 ∨ v 190 ∨ v 118 ∨ v 226 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 22 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b42 : ¬ v 42 := u8x0 (d18992 v h) (neg2 b15) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b4 : v 4 := u13x0 (d19037 v h) b122 b192 b228 (neg2 b23) b190 b226 (neg2 b22) b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  exact u5x5 h.g11.c1167 b6 b10 b74 b75 b16

theorem d19039 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 153 ∨ v 179 ∨ v 162 ∨ v 80 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 79 ∨ v 85 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b73 : v 73 := u5x1 h.g14.c1688 b27 b74 b31 b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  have b156 : ¬ v 156 := u17x0 (d19038 v h) (neg2 b23) (neg2 b15) b190 b118 b226 b34 (neg2 b29) (neg2 b22) b6 (neg2 b5) (neg2 b2) (neg2 b76) (neg2 b26) (neg2 b3) b74 b18
  have b158 : ¬ v 158 := u8x5 (d18945 v h) b156 b80 b79 b154 b157 b77 b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u5x3 (d16880 v h) b82 (neg2 b122) b121 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : ¬ v 42 := u8x0 (d18992 v h) (neg2 b15) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  exact u2x2 h.g26.c3507 (neg2 b161) b87

theorem d19040 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b29 : ¬ v 29 := u15x0 (d19039 v h) b153 b179 b162 b80 (neg2 b67) (neg2 b2) b79 b85 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b75 : v 75 := u5x3 h.g15.c1736 b27 b29 b74 b32
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b158 : ¬ v 158 := u8x5 (d18945 v h) b156 b80 b79 b154 b157 b77 b101
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : v 118 := u5x4 (d16880 v h) b82 (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g16.c1889 b34 (neg2 b81) b38 b71 (neg2 b84)

theorem d19041 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b80 : v 80 := u11x0 (d19040 v h) (neg2 b67) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b29 : ¬ v 29 := u7x0 (d9232 v h) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)
  have b31 : v 31 := u5x3 h.g15.c1741 b27 b29 b74 (neg2 b80)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19042 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 37 ∨ v 69 ∨ ¬ v 73 ∨ ¬ v 87 ∨ v 282 ∨ v 68 ∨ ¬ v 22 ∨ v 9 ∨ ¬ v 29 ∨ v 67 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b207 : ¬ v 207 := u3x0 h.g29.c3808 (neg2 b76) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4040 (neg2 b76) b21
  have b45 : v 45 := u10x0 (d18987 v h) b243 b207 b41 (neg2 b87) (neg2 b73) b67 b68 b9 b282
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45)
  exact u5x5 h.g17.c2191 b42 b69 b46 (neg2 b87) b48

theorem d19043 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 158 ∨ ¬ v 116 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  have b15 : ¬ v 15 := u17x2 (d19038 v h) (neg2 b156) (neg2 b23) b190 b118 b226 b34 (neg2 b29) (neg2 b22) b6 (neg2 b5) (neg2 b2) (neg2 b76) (neg2 b26) (neg2 b3) b74 b18
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b38 : ¬ v 38 := u15x0 (d19042 v h) (neg2 b40) (neg2 b37) b69 (neg2 b73) (neg2 b87) b282 b68 (neg2 b22) b9 (neg2 b29) b67 b41 (neg2 b76) (neg2 b26)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g3.c274 (neg2 b8) (neg2 b36) (neg2 b40)
  exact u5x5 h.g11.c1179 b6 b10 (neg2 b70) (neg2 b71) b16

theorem d19044 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 73 ∨ ¬ v 87 ∨ v 68 ∨ v 239 ∨ v 203 ∨ v 20 ∨ ¬ v 110 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b66 : v 66 := u5x2 h.g17.c2141 b41 b45 b67 b68
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d19045 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 120 ∨ v 192 ∨ v 228 ∨ v 190 ∨ v 118 ∨ v 226 ∨ ¬ v 5 ∨ ¬ v 73 ∨ ¬ v 87 ∨ v 12 ∨ v 239 ∨ v 203 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ v 193 ∨ v 121 ∨ v 229 ∨ ¬ v 26 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d19046 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 116 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b153 : v 153 := u14x0 (d19043 v h) (neg2 b158) (neg2 b116) b80 (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b42 : ¬ v 42 := u14x0 (d19044 v h) (neg2 b73) (neg2 b87) b68 b239 b203 b20 (neg2 b110) (neg2 b29) b67 (neg2 b2) b41 (neg2 b26) b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b4 : v 4 := u24x0 (d19045 v h) b120 b192 b228 b190 b118 b226 (neg2 b5) (neg2 b73) (neg2 b87) b12 b239 b203 b20 b80 (neg2 b2) b79 b41 b193 b121 b229 (neg2 b26) b25 (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b28 : ¬ v 28 := u4x3 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b26)
  have b95 : ¬ v 95 := u5x0 (d14368 v h) (neg2 b156) (neg2 b151) (neg2 b3) (neg2 b4)
  have b16 : v 16 := u5x4 h.g11.c1167 b6 b10 b74 b75
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b32 : ¬ v 32 := u4x3 h.g2.c237 (neg2 b4) (neg2 b16) (neg2 b26)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b256 : ¬ v 256 := u5x2 (d17315 v h) b24 (neg2 b73) b254 b255
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  exact u5x5 (d17069 v h) b256 b367 b365 (neg2 b76) b366

theorem d19048 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 271 ∨ ¬ v 266 ∨ ¬ v 122 ∨ v 162 ∨ v 68 ∨ v 239 ∨ v 203 ∨ ¬ v 110 ∨ ¬ v 8 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ v 121 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b42 : ¬ v 42 := u14x0 (d19044 v h) (neg2 b73) (neg2 b87) b68 b239 b203 b20 (neg2 b110) (neg2 b29) b67 (neg2 b2) b41 (neg2 b26) b25
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b94 : ¬ v 94 := u5x2 h.g20.c2800 b57 b61 b67 b68
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  exact u6x6 (d10187 v h) b57 b94 b383 b355 b60 (neg2 b204)

theorem d19050 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 22 ∨ ¬ v 8 ∨ v 80 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d19051 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b158 : ¬ v 158 := u13x0 (d19046 v h) (neg2 b116) b80 (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b107 : v 107 := u20x0 (d19048 v h) (neg2 b271) (neg2 b266) (neg2 b122) b162 b68 b239 b203 (neg2 b110) (neg2 b8) (neg2 b29) b67 (neg2 b2) b41 b121 (neg2 b26) (neg2 b3) b25 b106 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b26)
  have b201 : v 201 := u5x2 (d17233 v h) b7 b203 (neg2 b204) b202
  exact u3x3 h.g29.c3768 (neg2 b201) (neg2 b78) b28

theorem d19052 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 271 ∨ ¬ v 163 ∨ ¬ v 122 ∨ v 161 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 85 ∨ ¬ v 76 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  have b43 : ¬ v 43 := u7x1 (d16014 v h) (neg2 b19) (neg2 b22) b77 (neg2 b5) b79 b80
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b45 : v 45 := u5x1 h.g18.c2304 b43 b74 b75 (neg2 b88)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u6x6 (d16980 v h) b27 (neg2 b235) b315 (neg2 b78) b314 b313

theorem d19053 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b116 : ¬ v 116 := u12x0 (d19051 v h) b80 (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b158 : ¬ v 158 := u8x5 (d18998 v h) b41 b79 (neg2 b115) b80 b157 b77 b101
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b75 : v 75 := u15x0 (d19052 v h) (neg2 b271) (neg2 b163) (neg2 b122) b161 b80 (neg2 b29) (neg2 b2) b79 b85 (neg2 b76) (neg2 b26) b25 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b28 : ¬ v 28 := u4x3 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b26)
  have b201 : v 201 := u5x2 (d17233 v h) b7 b203 (neg2 b204) b202
  exact u3x3 h.g29.c3768 (neg2 b201) (neg2 b78) b28

theorem d19054 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 158 ∨ ¬ v 80 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ v 157 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b16 : ¬ v 16 := u4x1 h.g3.c293 (neg2 b4) (neg2 b42) (neg2 b48)
  have b6 : v 6 := u5x0 h.g11.c1173 b10 b74 b14 b16
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d19055 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b80 : v 80 := u11x0 (d19053 v h) (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u15x0 (d19054 v h) (neg2 b158) (neg2 b80) (neg2 b29) b67 (neg2 b2) b41 b157 b189 (neg2 b26) (neg2 b17) (neg2 b3) b25 b101 b74
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b48 : ¬ v 48 := u4x3 h.g3.c293 (neg2 b4) (neg2 b16) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u5x5 h.g17.c2152 b41 b45 (neg2 b86) b67 b48

theorem d19056 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 163 ∨ ¬ v 80 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d19057 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u11x0 (d19053 v h) (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b158 : ¬ v 158 := u11x0 (d19055 v h) (neg2 b29) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b78 : ¬ v 78 := u9x0 (d19056 v h) (neg2 b163) (neg2 b80) b67 (neg2 b2) b41 b189 (neg2 b26) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b20 : v 20 := u5x0 h.g13.c1437 b77 b78 b79 (neg2 b76)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b40 : ¬ v 40 := u4x3 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34)
  exact u5x5 h.g15.c1818 b33 b37 b66 b67 b40

theorem d19058 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 2 ∨ v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u10x0 (d19057 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b68 : v 68 := u5x4 h.g14.c1581 b25 b29 (neg2 b78) b67
  have b32 : v 32 := u5x4 h.g14.c1583 b25 b29 (neg2 b78) b67
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b158 : ¬ v 158 := u8x5 (d18998 v h) b41 b79 (neg2 b115) b80 b157 b77 b101
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b31 : ¬ v 31 := u6x1 (d18840 v h) (neg2 b32) (neg2 b26) (neg2 b2) b189 b153
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b34 : ¬ v 34 := u4x2 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b40)
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b19 : v 19 := u3x2 h.g26.c3518 (neg2 b162) (neg2 b76)
  have b5 : v 5 := u3x2 h.g26.c3516 (neg2 b162) (neg2 b68)
  have b120 : v 120 := u5x3 (d16880 v h) b82 (neg2 b122) b121 b118
  have b43 : ¬ v 43 := u7x1 (d16014 v h) (neg2 b19) (neg2 b22) b77 (neg2 b5) b79 b80
  have b23 : ¬ v 23 := u4x3 h.g0.c45 (neg2 b5) (neg2 b13) (neg2 b19)
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b73 : v 73 := u5x1 h.g18.c2250 b43 b74 b75 (neg2 b88)
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d19059 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 79 ∨ v 18 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : ¬ v 67 := u10x0 (d19041 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b29 : ¬ v 29 := u10x0 (d19057 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b80 : v 80 := u10x0 (d19058 v h) (neg2 b2) b79 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b66 : v 66 := u5x2 h.g13.c1573 b25 b29 b67 (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b115 : v 115 := u3x2 (d16321 v h) (neg2 b66) b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b153 : ¬ v 153 := u4x1 (d17162 v h) (neg2 b66) b152 b151
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b31 : v 31 := u5x3 h.g15.c1741 b27 b29 b74 (neg2 b80)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d19060 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 34 ∨ v 2 ∨ v 79 ∨ v 41 ∨ v 157 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b115 : ¬ v 115 := u8x2 (d18998 v h) b41 b79 b80 b157 (neg2 b158) b77 b101
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b22 : v 22 := u5x2 h.g13.c1455 b20 b77 b79 (neg2 b76)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b33 : ¬ v 33 := u8x0 (d19050 v h) (neg2 b22) (neg2 b8) b80 b79 (neg2 b17) (neg2 b3) b77
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  exact u7x7 (d18960 v h) b67 (neg2 b34) b33 (neg2 b26) b68 b66 b25

theorem d19061 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 116 ∨ v 2 ∨ v 41 ∨ v 157 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d19062 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 66 ∨ v 41 ∨ v 157 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  exact u4x4 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b42) (neg2 b48)

theorem d19063 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 116 ∨ v 111 ∨ v 41 ∨ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d19064 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b2 : ¬ v 2 := u9x0 (d19059 v h) b79 b18 b41 (neg2 b76) b189 (neg2 b26) b25 b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b80 : v 80 := u12x0 (d19060 v h) (neg2 b34) b2 b79 b41 b157 (neg2 b76) (neg2 b26) (neg2 b17) (neg2 b3) b25 b101
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b156 : ¬ v 156 := u6x0 (d19063 v h) b116 b111 b41 b25 b18
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  exact u11x11 (d19062 v h) b156 (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 b157 (neg2 b26) (neg2 b3) b101

theorem d19065 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 122 ∨ v 192 ∨ v 228 ∨ ¬ v 156 ∨ ¬ v 23 ∨ ¬ v 73 ∨ ¬ v 76 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b22 : ¬ v 22 := u13x7 (d19037 v h) b4 b122 b192 b228 (neg2 b23) b190 b226 b193 b229 (neg2 b17) (neg2 b3) (neg2 b70)
  exact u5x5 h.g12.c1401 b18 (neg2 b73) b22 b71 (neg2 b76)

theorem d19066 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 23 ∨ ¬ v 15 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b42 : ¬ v 42 := u8x0 (d18992 v h) (neg2 b15) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b4 : v 4 := u11x0 (d19065 v h) b122 b192 b228 (neg2 b156) (neg2 b23) (neg2 b73) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  exact u5x5 h.g11.c1167 b6 b10 b74 b75 b16

theorem d19067 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 88 ∨ ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b156 : ¬ v 156 := u13x0 (d19066 v h) (neg2 b23) (neg2 b15) b34 (neg2 b29) (neg2 b73) (neg2 b5) (neg2 b2) (neg2 b76) (neg2 b26) (neg2 b3) b74 b18
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  exact u5x5 h.g11.c1182 b6 b10 (neg2 b70) b14 b16

theorem d19068 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b78 : ¬ v 78 := u13x0 (d19067 v h) b88 (neg2 b158) (neg2 b29) (neg2 b67) (neg2 b2) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b156 : v 156 := u10x1 (d19017 v h) b154 (neg2 b7) b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b6 : ¬ v 6 := u8x2 (d18718 v h) b80 b78 b27 b43 b77 (neg2 b70) b106
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b199 : ¬ v 199 := u9x0 (d18417 v h) b376 b348 b320 b42 b85 b43 b122 b6
  have b230 : v 230 := u8x0 (d18650 v h) b42 b34 b122 (neg2 b158) b6 b43 b18
  exact u5x5 h.g35.c4502 b18 b34 b163 b199 (neg2 b230)

theorem d19069 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b88 : v 88 := u13x0 (d19068 v h) (neg2 b158) (neg2 b29) (neg2 b67) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b40 : v 40 := u5x4 h.g16.c1980 b35 b37 b74 b75
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b83 : ¬ v 83 := u5x3 h.g16.c2008 b36 b77 b78 b80
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b6 : ¬ v 6 := u8x2 (d18718 v h) b80 b78 b27 b43 b77 (neg2 b70) b106
  have b4 : v 4 := u12x5 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b190 b226 b6 b43 (neg2 b70) b118
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  exact u5x5 h.g11.c1167 b6 b10 b74 b75 b16

theorem d19070 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 163 ∨ v 161 ∨ v 27 ∨ v 115 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  exact u2x2 h.g26.c3515 (neg2 b162) b88

theorem d19071 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 67 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b78 : ¬ v 78 := u7x0 (d19070 v h) (neg2 b163) b161 b27 b115 b41 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b235 : ¬ v 235 := u6x1 (d17028 v h) b27 (neg2 b79) b341 b342 b343
  have b240 : ¬ v 240 := u6x0 (d17029 v h) b28 (neg2 b79) b341 b342 b343
  have b42 : v 42 := u5x2 h.g35.c4492 b18 (neg2 b122) b199 b235
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b8 : ¬ v 8 := u7x4 (d15564 v h) (neg2 b49) b77 b78 b80 (neg2 b3) (neg2 b17)
  have b6 : ¬ v 6 := u8x2 (d18718 v h) b80 b78 b27 b43 b77 (neg2 b70) b106
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b20 : ¬ v 20 := u8x3 (d15510 v h) (neg2 b49) (neg2 b14) b77 b80 b78 (neg2 b3) (neg2 b17)
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d19072 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b261 : ¬ v 261 := u11x0 (d19071 v h) (neg2 b67) (neg2 b2) b80 (neg2 b79) b41 (neg2 b26) (neg2 b3) b25 b106 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b29 : ¬ v 29 := u12x1 (d19069 v h) (neg2 b158) (neg2 b67) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b32 : v 32 := u5x4 h.g15.c1739 b27 b29 b74 (neg2 b79)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b255 : ¬ v 255 := u3x0 h.g33.c4113 (neg2 b67) b15
  have b219 : ¬ v 219 := u3x0 h.g30.c3881 (neg2 b67) b15
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b68 : v 68 := u5x4 h.g13.c1575 b25 b29 b66 (neg2 b79)
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19073 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 158 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b34 : ¬ v 34 := u7x4 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b26) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b73 : v 73 := u5x1 h.g14.c1697 b27 (neg2 b78) b31 b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b23 : v 23 := u7x0 (d19036 v h) b180 (neg2 b73) b214 b250 b142 (neg2 b76)
  have b15 : v 15 := u6x1 (d18435 v h) (neg2 b79) b218 b184 b254 b32
  have b156 : ¬ v 156 := u13x0 (d19066 v h) (neg2 b23) (neg2 b15) b34 (neg2 b29) (neg2 b73) (neg2 b5) (neg2 b2) (neg2 b76) (neg2 b26) (neg2 b3) b74 b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d19074 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 116 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 151 ∨ v 41 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b86 : ¬ v 86 := u5x2 h.g17.c2150 b41 b45 b67 b68
  have b46 : v 46 := u5x2 h.g17.c2159 b41 b45 b67 b68
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b11 : ¬ v 11 := u4x1 h.g1.c123 (neg2 b2) (neg2 b42) (neg2 b46)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d19075 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 122 ∨ v 192 ∨ v 228 ∨ ¬ v 73 ∨ ¬ v 44 ∨ ¬ v 156 ∨ v 78 ∨ ¬ v 76 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b23 : ¬ v 23 := u11x5 (d19065 v h) b4 b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b20 : v 20 := u5x0 h.g13.c1470 (neg2 b73) b78 b23 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19076 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 183 ∨ v 255 ∨ v 219 ∨ v 153 ∨ v 42 ∨ ¬ v 44 ∨ v 75 ∨ ¬ v 87 ∨ v 68 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b183 : ¬ v 183 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b16 : v 16 := u5x4 h.g11.c1167 b6 b10 b74 b75
  have b72 : ¬ v 72 := u5x4 h.g11.c1175 b6 b10 (neg2 b70) b75
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d19077 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 116 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : ¬ v 67 := u10x0 (d19072 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b42 : ¬ v 42 := u10x0 (d19074 v h) (neg2 b44) (neg2 b116) (neg2 b29) b67 (neg2 b2) b151 b41 b189 (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b4 : ¬ v 4 := u18x0 (d19076 v h) b183 b255 b219 b153 b42 (neg2 b44) b75 (neg2 b87) b68 (neg2 b29) b67 (neg2 b2) b41 b189 (neg2 b26) (neg2 b70) b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b122 : v 122 := u12x1 (d19075 v h) b4 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19078 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b67 : ¬ v 67 := u10x0 (d19072 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b78 : ¬ v 78 := u12x0 (d19073 v h) (neg2 b158) (neg2 b29) b67 (neg2 b2) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b156 : ¬ v 156 := u13x0 (d19077 v h) (neg2 b116) b78 (neg2 b29) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d19079 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b67 : ¬ v 67 := u10x0 (d19072 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u12x0 (d19073 v h) (neg2 b158) (neg2 b29) b67 (neg2 b2) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u12x0 (d19078 v h) (neg2 b158) (neg2 b29) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b153 : v 153 := u7x3 (d9232 v h) (neg2 b29) b189 b225 (neg2 b34) (neg2 b26) (neg2 b2)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b33 : v 33 := u5x0 h.g15.c1825 b37 (neg2 b82) b67 b68
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  exact u12x12 (d19075 v h) b4 b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18

theorem d19080 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 163 ∨ v 67 ∨ ¬ v 2 ∨ ¬ v 79 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  exact u7x7 (d19070 v h) (neg2 b78) (neg2 b163) b161 b27 b115 b41 b25

theorem d19081 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 116 ∨ v 78 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 80 ∨ v 151 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b44 : ¬ v 44 := u10x1 (d19074 v h) (neg2 b42) (neg2 b116) (neg2 b29) b67 (neg2 b2) b151 b41 b189 (neg2 b26)
  have b86 : ¬ v 86 := u5x2 h.g17.c2150 b41 b45 b67 b68
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  exact u4x4 (d11926 v h) b41 b87 b86 (neg2 b116)

theorem d19082 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 163 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 80 ∨ ¬ v 79 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u9x0 (d19080 v h) (neg2 b163) b67 (neg2 b2) (neg2 b79) b41 b189 (neg2 b26) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b42 : ¬ v 42 := u12x0 (d19081 v h) (neg2 b116) b78 (neg2 b29) b67 (neg2 b2) b80 b151 b41 b189 (neg2 b26) b77
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  exact u3x3 h.g26.c3511 (neg2 b161) (neg2 b79) b27

theorem d19083 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b67 : ¬ v 67 := u10x0 (d19072 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u11x0 (d19079 v h) (neg2 b29) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b78 : ¬ v 78 := u9x0 (d19080 v h) (neg2 b163) b67 (neg2 b2) (neg2 b79) b41 b189 (neg2 b26) b25
  have b116 : ¬ v 116 := u12x0 (d19082 v h) (neg2 b163) (neg2 b29) b67 (neg2 b2) b80 (neg2 b79) b41 b189 (neg2 b26) b25 b101
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : v 153 := u7x3 (d9232 v h) (neg2 b29) b189 b225 (neg2 b34) (neg2 b26) (neg2 b2)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b33 : v 33 := u5x0 h.g15.c1825 b37 (neg2 b82) b67 b68
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b83 : ¬ v 83 := u7x3 (d12514 v h) b78 (neg2 b3) (neg2 b17) b80 (neg2 b33) b77
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b73 : ¬ v 73 := u3x1 h.g23.c3229 (neg2 b118) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  exact u5x5 h.g36.c4673 b5 b35 (neg2 b163) b189 b225

theorem d19084 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 29 ∨ ¬ v 79 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b68 : v 68 := u5x4 h.g14.c1584 b25 b29 (neg2 b78) (neg2 b79)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d19085 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 29 ∨ v 67 ∨ ¬ v 2 ∨ v 112 ∨ v 151 ∨ v 41 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b66 : v 66 := u5x2 h.g13.c1572 b25 b29 b67 b68
  have b153 : v 153 := u10x7 (d18997 v h) b68 b189 b67 b29 b112 (neg2 b26) (neg2 b2) b25 b74
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  exact u4x4 (d17162 v h) (neg2 b66) (neg2 b153) b152 b151

theorem d19086 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b67 : ¬ v 67 := u10x0 (d19072 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b29 : ¬ v 29 := u10x0 (d19083 v h) (neg2 b2) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b116 : ¬ v 116 := u11x0 (d19085 v h) b29 b67 (neg2 b2) b112 b151 b41 b189 (neg2 b26) b25 b74
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b32 : v 32 := u5x4 h.g13.c1577 b25 b29 b66 (neg2 b79)
  have b68 : v 68 := u5x4 h.g13.c1575 b25 b29 b66 (neg2 b79)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b153 : v 153 := u5x2 h.g44.c6127 b15 b40 b189 b225
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d19087 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 79 ∨ v 41 ∨ v 157 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b116 : v 116 := u5x1 (d19061 v h) (neg2 b67) b2 b41 b157
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d19088 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 75 ∨ v 37 ∨ v 67 ∨ ¬ v 34 ∨ v 266 ∨ v 66 ∨ ¬ v 79 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b33 : v 33 := u5x0 h.g15.c1817 b37 b66 b67 (neg2 b84)
  have b35 : v 35 := u5x0 h.g16.c1979 b37 b74 b75 (neg2 b84)
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b6 : ¬ v 6 := u4x1 h.g3.c254 (neg2 b3) (neg2 b33) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g4.c394 (neg2 b17) (neg2 b33) (neg2 b35)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d19089 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 44 ∨ v 78 ∨ ¬ v 73 ∨ ¬ v 156 ∨ ¬ v 29 ∨ v 67 ∨ ¬ v 34 ∨ v 66 ∨ v 122 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b33 : v 33 := u7x2 (d18960 v h) b67 (neg2 b34) (neg2 b26) b68 b66 b25
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b4 : ¬ v 4 := u4x1 h.g3.c253 (neg2 b3) (neg2 b33) (neg2 b34)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  exact u12x12 (d19075 v h) b4 b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18

theorem d19090 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 153 ∨ ¬ v 44 ∨ ¬ v 87 ∨ ¬ v 29 ∨ v 2 ∨ v 41 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  have b48 : v 48 := u5x4 h.g17.c2146 b41 b45 b66 (neg2 b87)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b15 : ¬ v 15 := u4x1 h.g1.c134 (neg2 b7) (neg2 b44) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c629 (neg2 b34) (neg2 b42) (neg2 b48)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d19091 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b2 : ¬ v 2 := u9x0 (d19086 v h) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b67 : ¬ v 67 := u10x0 (d19087 v h) (neg2 b34) b2 (neg2 b79) b41 b157 (neg2 b26) (neg2 b3) b25 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b156 : v 156 := u11x0 (d19062 v h) (neg2 b29) b67 (neg2 b34) (neg2 b158) b66 b41 b157 (neg2 b26) (neg2 b3) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b84 : ¬ v 84 := u14x0 (d19088 v h) b75 b37 b67 (neg2 b34) b266 b66 (neg2 b79) (neg2 b76) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b68 : v 68 := u17x0 (d19089 v h) (neg2 b44) b78 (neg2 b73) (neg2 b156) (neg2 b29) b67 (neg2 b34) b66 b122 b41 (neg2 b76) (neg2 b26) (neg2 b3) b25 (neg2 b70) b18
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b42 : ¬ v 42 := u9x0 (d19090 v h) b153 (neg2 b44) (neg2 b87) (neg2 b29) b2 b41 b189 (neg2 b26)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b4 : v 4 := u12x0 (d19075 v h) b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b11 : ¬ v 11 := u4x3 (d14442 v h) b2 (neg2 b4) (neg2 b68)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d19092 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 87 ∨ v 153 ∨ ¬ v 32 ∨ ¬ v 34 ∨ v 66 ∨ v 41 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  have b48 : ¬ v 48 := u4x3 h.g6.c545 (neg2 b26) (neg2 b32) (neg2 b42)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b45 : v 45 := u5x1 h.g17.c2146 b41 b66 (neg2 b87) b48
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d19093 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u9x0 (d19086 v h) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b29 : ¬ v 29 := u9x0 (d19091 v h) b80 b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b78 : ¬ v 78 := u4x0 (d19084 v h) b29 (neg2 b79) b25
  have b32 : v 32 := u5x4 h.g13.c1577 b25 b29 b66 (neg2 b79)
  have b68 : v 68 := u5x4 h.g13.c1575 b25 b29 b66 (neg2 b79)
  have b152 : ¬ v 152 := u2x1 (d16341 v h) (neg2 b68)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b42 : ¬ v 42 := u10x0 (d19092 v h) (neg2 b44) (neg2 b87) b153 (neg2 b32) (neg2 b34) b66 b41 b189 (neg2 b26)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b4 : v 4 := u12x0 (d19075 v h) b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b11 : ¬ v 11 := u4x3 (d14442 v h) b2 (neg2 b4) (neg2 b68)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34) (neg2 b38)

theorem d19094 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : v 79 := u8x0 (d19064 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b80 : v 80 := u8x0 (d19093 v h) b41 (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b2 : ¬ v 2 := u7x6 (d9232 v h) (neg2 b29) b189 b225 b153 (neg2 b34) (neg2 b26)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1684 b27 b74 (neg2 b79) (neg2 b80)
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b68 : v 68 := u17x0 (d19089 v h) (neg2 b44) b78 (neg2 b73) (neg2 b156) (neg2 b29) b67 (neg2 b34) b66 b122 b41 (neg2 b76) (neg2 b26) (neg2 b3) b25 (neg2 b70) b18
  have b42 : ¬ v 42 := u9x0 (d19090 v h) b153 (neg2 b44) (neg2 b87) (neg2 b29) b2 b41 b189 (neg2 b26)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b4 : v 4 := u12x0 (d19075 v h) b122 b192 b228 (neg2 b73) (neg2 b44) (neg2 b156) b78 (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b11 : ¬ v 11 := u4x3 (d14442 v h) b2 (neg2 b4) (neg2 b68)
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b30 : v 30 := u4x0 (d7686 v h) (neg2 b79) (neg2 b80) b11
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d19095 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u7x7 (d15480 v h) (neg2 b41) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)

theorem d19096 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 75 ∨ ¬ v 67 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b183 : ¬ v 183 := u3x0 h.g27.c3649 (neg2 b67) b15
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b184 : ¬ v 184 := u5x2 (d17211 v h) b24 (neg2 b73) b182 b183
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d19097 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 34 ∨ v 182 ∨ v 178 ∨ ¬ v 156 ∨ ¬ v 78 ∨ ¬ v 73 ∨ ¬ v 67 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b23 : ¬ v 23 := u13x1 (d19066 v h) (neg2 b156) (neg2 b15) b34 (neg2 b29) (neg2 b73) (neg2 b5) (neg2 b2) (neg2 b76) (neg2 b26) (neg2 b3) b74 b18
  have b179 : ¬ v 179 := u3x0 h.g27.c3626 (neg2 b76) b23
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  exact u7x7 (d19036 v h) b23 b180 (neg2 b73) b214 b250 b142 (neg2 b76)

theorem d19098 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 122 ∨ v 192 ∨ v 228 ∨ ¬ v 156 ∨ ¬ v 73 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b193 : ¬ v 193 := u3x0 h.g28.c3717 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19099 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 182 ∨ v 178 ∨ v 120 ∨ v 192 ∨ v 228 ∨ ¬ v 156 ∨ ¬ v 78 ∨ ¬ v 73 ∨ ¬ v 67 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 151 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inl z))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b170 : ¬ v 170 := u3x0 h.g26.c3566 (neg2 b67) b9
  have b134 : ¬ v 134 := u3x0 h.g24.c3334 (neg2 b67) b9
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b153 : v 153 := u16x0 (d19097 v h) b34 b182 b178 (neg2 b156) (neg2 b78) (neg2 b73) (neg2 b67) (neg2 b29) (neg2 b2) (neg2 b76) b189 (neg2 b26) (neg2 b3) b74 b18
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b4 : v 4 := u11x0 (d19098 v h) b122 b192 b228 (neg2 b156) (neg2 b73) (neg2 b41) (neg2 b76) (neg2 b3) (neg2 b70) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b21 : v 21 := u8x6 (d12992 v h) b10 (neg2 b76) b206 b170 b242 b134 (neg2 b70)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d19100 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 78 ∨ ¬ v 67 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b42 : ¬ v 42 := u12x0 (d19096 v h) b75 (neg2 b67) (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b41) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b34 : v 34 := u20x0 (d19099 v h) b182 b178 b120 b192 b228 (neg2 b156) (neg2 b78) (neg2 b73) (neg2 b67) (neg2 b84) (neg2 b29) b151 (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  exact u5x5 h.g16.c1979 b35 b37 b74 b75 (neg2 b84)

theorem d19101 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 156 ∨ v 154 ∨ ¬ v 41 ∨ v 157 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u4x4 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41) (neg2 b42)

theorem d19102 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 122 ∨ ¬ v 67 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 121 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b75 : v 75 := u12x1 (d19096 v h) (neg2 b42) (neg2 b67) (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b41) (neg2 b26) (neg2 b17) (neg2 b3) (neg2 b70) b74
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  exact u3x3 h.g23.c3245 (neg2 b120) (neg2 b75) b18

theorem d19103 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 67 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b79 : v 79 := u7x0 (d19095 v h) b80 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b156 : ¬ v 156 := u13x0 (d19100 v h) (neg2 b78) (neg2 b67) (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b42 : ¬ v 42 := u12x0 (d19102 v h) (neg2 b122) (neg2 b67) (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b41) b121 (neg2 b26) (neg2 b3) b74 b18
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b343 : v 343 := u6x5 (d17028 v h) b27 (neg2 b235) (neg2 b79) b341 b342
  have b315 : v 315 := u6x2 (d16980 v h) b27 (neg2 b235) (neg2 b78) b314 b313
  have b28 : v 28 := u3x2 h.g52.c7112 (neg2 b343) (neg2 b204)
  have b212 : v 212 := u2x1 h.g49.c6876 (neg2 b315)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b30 : v 30 := u3x2 h.g46.c6517 (neg2 b271) (neg2 b212)
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d19104 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u8x2 (d12602 v h) (neg2 b17) (neg2 b41) b80 (neg2 b3) (neg2 b70) b78 b77
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1443 b20 b77 b78 (neg2 b76)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d19105 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 121 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b15 : ¬ v 15 := u8x1 (d18992 v h) (neg2 b42) b75 (neg2 b5) (neg2 b29) (neg2 b26) (neg2 b2) b74
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b48 : v 48 := u5x4 h.g18.c2308 b43 b45 b74 (neg2 b87)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u6x6 (d18435 v h) (neg2 b79) b15 b218 b184 b254 b32

theorem d19106 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  exact u5x5 h.g36.c4682 b5 b35 b43 b189 b225

theorem d19107 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 157 ∨ v 121 ∨ v 189 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g3.c281 (neg2 b3) (neg2 b41) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : v 37 := u5x1 h.g40.c5170 b9 b45 b189 b225
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b156 : ¬ v 156 := u12x0 (d19105 v h) b34 (neg2 b42) (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b41) b121 (neg2 b26) (neg2 b3) b74 b18
  have b27 : ¬ v 27 := u6x0 (d19106 v h) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b75 : ¬ v 75 := u3x1 h.g23.c3245 (neg2 b120) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b88 : ¬ v 88 := u5x4 h.g18.c2304 b43 b45 b74 b75
  have b162 : v 162 := u7x1 (d18632 v h) (neg2 b79) (neg2 b163) b160 b43 b27 b106
  exact u2x2 h.g26.c3515 (neg2 b162) b88

theorem d19108 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 156 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u4x3 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b72 : ¬ v 72 := u5x4 h.g11.c1175 b6 b10 (neg2 b70) b75
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b12 : ¬ v 12 := u4x1 h.g3.c285 (neg2 b3) (neg2 b41) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  exact u8x8 (d14522 v h) (neg2 b73) b176 b12 b247 b139 b211 b22 (neg2 b71)

theorem d19109 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b4 : ¬ v 4 := u11x0 (d19108 v h) (neg2 b156) b42 (neg2 b29) (neg2 b2) (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b3) b106 b18
  have b122 : v 122 := u11x1 (d19098 v h) b4 b192 b228 (neg2 b156) (neg2 b73) (neg2 b41) (neg2 b76) (neg2 b3) (neg2 b70) b18
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d19110 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 261 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b343 : v 343 := u6x5 (d17028 v h) b27 (neg2 b235) (neg2 b79) b341 b342
  have b93 : ¬ v 93 := u4x3 (d17355 v h) b106 b107 b59
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b234 : v 234 := u4x3 (d17273 v h) b93 (neg2 b235) b233
  have b31 : v 31 := u3x2 h.g46.c6518 (neg2 b271) (neg2 b216)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  exact u5x5 h.g21.c2960 b59 b61 b74 b63 (neg2 b96)

theorem d19111 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 189 ∨ ¬ v 26 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b3 : v 3 := u4x0 (d19035 v h) b25 b74 b18
  have b41 : v 41 := u7x0 (d19094 v h) (neg2 b76) b189 (neg2 b26) b25 b74 b18
  have b156 : ¬ v 156 := u10x0 (d19109 v h) b42 (neg2 b29) (neg2 b2) (neg2 b41) (neg2 b76) (neg2 b26) (neg2 b3) b106 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b118 : ¬ v 118 := u3x0 h.g23.c3229 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b158 : ¬ v 158 := u7x0 (d19101 v h) b156 b154 (neg2 b41) b157 (neg2 b3) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b107 : v 107 := u10x0 (d19110 v h) (neg2 b261) b42 (neg2 b29) (neg2 b79) (neg2 b2) (neg2 b26) b25 b74 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d19112 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 274 ∨ v 302 ∨ v 5 ∨ ¬ v 75 ∨ v 156 ∨ v 42 ∨ v 67 ∨ v 9 ∨ ¬ v 29 ∨ v 68 ∨ ¬ v 41 ∨ ¬ v 76 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 101 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3485 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b154 : v 154 := u7x2 (d19101 v h) (neg2 b158) b156 (neg2 b41) b157 (neg2 b3) b101
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b66 : ¬ v 66 := u5x2 (d16958 v h) (neg2 b244) b9 b302 b303
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b4 : ¬ v 4 := u4x1 h.g3.c309 (neg2 b3) (neg2 b49) (neg2 b50)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b69 : ¬ v 69 := u3x1 h.g25.c3460 (neg2 b154) b4
  have b22 : v 22 := u5x2 h.g12.c1377 b18 b69 (neg2 b75) (neg2 b76)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d19113 (v : Nat → Prop) (h : Inputs v) : v 118 ∨ ¬ v 122 ∨ ¬ v 33 ∨ v 120 ∨ v 121 ∨ ¬ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : ¬ v 118 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u6x0 (d16881 v h) (neg2 b70) (neg2 b122) b121 b120 b118
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

end Cached8101.EightSquare
