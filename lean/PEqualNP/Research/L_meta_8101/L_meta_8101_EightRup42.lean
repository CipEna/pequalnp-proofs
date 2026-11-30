import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup41

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d20616 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : ¬ v 2 := u7x0 (d20610 v h) b101 (neg2 b78) b79 (neg2 b76) b6 b25
  have b3 : ¬ v 3 := u9x0 (d20613 v h) (neg2 b17) (neg2 b26) (neg2 b70) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u7x1 (d20612 v h) b3 b2 (neg2 b17) (neg2 b26) (neg2 b76) b25
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b189 : v 189 := u14x0 (d20615 v h) (neg2 b46) b33 (neg2 b8) b80 b3 b2 (neg2 b17) (neg2 b26) b101 (neg2 b20) (neg2 b76) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b75 : ¬ v 75 := u11x1 (d20543 v h) (neg2 b29) b2 b80 b79 (neg2 b78) (neg2 b41) b3 (neg2 b76) b6 b25
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : ¬ v 43 := u4x2 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b46)
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b37 : v 37 := u5x1 h.g40.c5315 b21 b163 b199 (neg2 b244)
  have b34 : v 34 := u4x1 (d19501 v h) (neg2 b194) b2 (neg2 b158)
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d20617 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u5x0 (d20573 v h) (neg2 b78) b106 (neg2 b76) b25
  have b2 : ¬ v 2 := u7x0 (d20610 v h) b101 (neg2 b78) b79 (neg2 b76) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b3 : ¬ v 3 := u9x0 (d20613 v h) (neg2 b17) (neg2 b26) (neg2 b70) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u7x1 (d20612 v h) b3 b2 (neg2 b17) (neg2 b26) (neg2 b76) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b80 : v 80 := u7x0 (d20616 v h) b101 (neg2 b78) b79 (neg2 b76) b6 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b189 : v 189 := u12x0 (d20555 v h) b42 (neg2 b17) b2 b71 (neg2 b83) (neg2 b29) (neg2 b26) b3 b106 (neg2 b76) b6
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20618 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 27 ∨ ¬ v 69 ∨ ¬ v 2 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b17 : ¬ v 17 := u7x5 (d18224 v h) b80 (neg2 b20) b25 b79 (neg2 b69) (neg2 b3)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b21 : v 21 := u5x1 h.g12.c1347 b17 b22 b67 (neg2 b76)
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b189 : v 189 := u6x5 (d19603 v h) b7 b9 (neg2 b21) b153 (neg2 b20)
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b19 : v 19 := u6x0 (d16975 v h) (neg2 b235) b310 (neg2 b74) b311 b309
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  exact u4x4 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27) (neg2 b28)

theorem d20619 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 153 ∨ v 161 ∨ v 156 ∨ ¬ v 80 ∨ v 85 ∨ v 154 ∨ ¬ v 27 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b26 : ¬ v 26 := u7x3 (d18985 v h) (neg2 b27) b189 b67 (neg2 b2) b153 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : v 19 := u6x0 (d17895 v h) (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  exact u4x4 (d9352 v h) (neg2 b19) (neg2 b36) (neg2 b20) b5

theorem d20620 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b101 : v 101 := u6x0 (d20617 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b80 : v 80 := u10x0 (d20618 v h) b41 (neg2 b27) (neg2 b69) (neg2 b2) (neg2 b78) b79 (neg2 b74) (neg2 b76) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b189 : v 189 := u14x0 (d20619 v h) b153 b161 b156 (neg2 b80) b85 b154 (neg2 b27) (neg2 b2) (neg2 b78) (neg2 b20) (neg2 b76) b6 b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b86 : v 86 := u10x1 (d19267 v h) (neg2 b187) b66 (neg2 b80) (neg2 b44) (neg2 b240) b41 (neg2 b29) b371 b369
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b28 : ¬ v 28 := u4x1 h.g6.c546 (neg2 b27) (neg2 b43) (neg2 b44)
  have b48 : v 48 := u5x4 h.g17.c2152 b41 b45 (neg2 b86) b67
  have b314 : v 314 := u6x4 (d16982 v h) (neg2 b240) b28 b315 (neg2 b78) b313
  have b370 : v 370 := u6x5 (d17079 v h) (neg2 b240) b28 b371 b369 (neg2 b80)
  have b32 : ¬ v 32 := u4x1 h.g6.c550 (neg2 b27) (neg2 b43) (neg2 b48)
  have b184 : ¬ v 184 := u3x1 h.g49.c6875 (neg2 b314) b32
  exact u2x2 h.g54.c7332 (neg2 b370) b184

theorem d20621 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u6x0 (d20620 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b101 : v 101 := u6x0 (d20617 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b17 : ¬ v 17 := u7x5 (d18224 v h) b80 (neg2 b20) b25 b79 (neg2 b69) (neg2 b3)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b33 : ¬ v 33 := u11x6 (d18083 v h) b80 b77 (neg2 b76) (neg2 b69) (neg2 b74) (neg2 b41) b6 b79 b17 (neg2 b3)
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1347 b17 b22 b67 (neg2 b76)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  exact u6x6 (d19603 v h) b7 b9 (neg2 b21) b153 (neg2 b20) b189

theorem d20622 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 189 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 29 ∨ v 152 ∨ ¬ v 41 ∨ ¬ v 27 ∨ ¬ v 2 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b17 : v 17 := u5x0 h.g12.c1338 b21 (neg2 b74) b67 (neg2 b76)
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d20623 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 189 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 101 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b26 : ¬ v 26 := u14x0 (d20622 v h) b189 b67 (neg2 b83) (neg2 b29) b152 (neg2 b41) (neg2 b27) (neg2 b2) (neg2 b78) (neg2 b20) (neg2 b74) (neg2 b76) b25
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b161 : v 161 := u14x2 (d20619 v h) b189 b153 b156 (neg2 b80) b85 b154 (neg2 b27) (neg2 b2) (neg2 b78) (neg2 b20) (neg2 b76) b6 b25
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  exact u3x3 h.g23.c3247 (neg2 b120) (neg2 b87) b42

theorem d20624 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 101 ∨ ¬ v 78 ∨ ¬ v 20 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b26 : ¬ v 26 := u14x0 (d20622 v h) b189 b67 (neg2 b83) (neg2 b29) b152 (neg2 b41) (neg2 b27) (neg2 b2) (neg2 b78) (neg2 b20) (neg2 b74) (neg2 b76) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b17 : ¬ v 17 := u10x0 (d20623 v h) b189 (neg2 b80) (neg2 b41) (neg2 b101) (neg2 b78) (neg2 b20) (neg2 b76) b6 b25
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b153 : v 153 := u6x3 (d19603 v h) b7 b9 (neg2 b21) (neg2 b20) b189
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b151 : v 151 := u5x4 (d17163 v h) (neg2 b74) b17 (neg2 b153) b152
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b197 : v 197 := u6x5 (d17227 v h) b6 (neg2 b69) b196 (neg2 b199) b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b235 : ¬ v 235 := u6x1 (d16975 v h) b19 b310 (neg2 b74) b311 b309
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b49 : v 49 := u4x3 (d8008 v h) (neg2 b153) b17 b235
  exact u5x5 (d18978 v h) (neg2 b156) (neg2 b49) (neg2 b91) (neg2 b33) (neg2 b83)

theorem d20625 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  exact u4x4 (d19598 v h) b52 b7 b44 b36

theorem d20626 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b101 : v 101 := u6x0 (d20617 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b41 : v 41 := u6x0 (d20620 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b80 : v 80 := u6x0 (d20621 v h) (neg2 b78) b79 (neg2 b76) b6 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b189 : v 189 := u9x0 (d20624 v h) (neg2 b80) (neg2 b41) (neg2 b101) (neg2 b78) (neg2 b20) (neg2 b76) b6 b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b17 : ¬ v 17 := u6x0 (d20625 v h) (neg2 b49) (neg2 b33) (neg2 b41) b7 (neg2 b20)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b161 : v 161 := u6x3 (d17171 v h) b6 (neg2 b69) (neg2 b163) b162 b160
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b51 : v 51 := u3x2 h.g26.c3513 (neg2 b161) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d20627 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u5x0 h.g13.c1446 b77 (neg2 b74) b79 (neg2 b76)
  have b78 : ¬ v 78 := u5x0 (d20626 v h) b79 (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : v 17 := u4x2 (d16437 v h) (neg2 b76) (neg2 b75) (neg2 b74)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : v 41 := u7x2 (d20518 v h) b79 b78 b3 (neg2 b76) b6 b25
  have b189 : ¬ v 189 := u8x3 (d19034 v h) b79 (neg2 b41) (neg2 b17) b78 (neg2 b76) b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b24 : ¬ v 24 := u4x1 h.g5.c427 (neg2 b17) (neg2 b41) (neg2 b48)
  have b7 : v 7 := u20x0 (d20570 v h) b157 b81 (neg2 b48) b86 b189 (neg2 b75) (neg2 b20) (neg2 b35) b79 (neg2 b83) b78 b160 b124 b196 b266 (neg2 b158) b153 b106 (neg2 b76)
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b2 : ¬ v 2 := u3x2 (d20413 v h) (neg2 b7) (neg2 b20)
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d20628 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  exact u8x8 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 (neg2 b26) b106

theorem d20629 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 189 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d20630 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b101 : v 101 := u6x0 (d20628 v h) (neg2 b78) (neg2 b2) (neg2 b79) (neg2 b76) b6
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : v 23 := u5x3 h.g13.c1452 b20 b77 (neg2 b74) (neg2 b76)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b35) (neg2 b39)
  have b71 : v 71 := u8x7 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26
  have b161 : v 161 := u6x2 (d17895 v h) b19 (neg2 b163) b85 (neg2 b74) (neg2 b76)
  exact u3x3 h.g26.c3509 (neg2 b161) (neg2 b71) b6

theorem d20631 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : v 101 := u6x0 (d20628 v h) (neg2 b78) (neg2 b2) (neg2 b79) (neg2 b76) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u8x0 (d20630 v h) b189 b41 (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b71 : v 71 := u8x7 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  exact u6x6 (d17895 v h) b19 (neg2 b163) b161 b85 (neg2 b74) (neg2 b76)

theorem d20632 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 57 ∨ v 153 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b63 : ¬ v 63 := u4x3 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u5x5 h.g43.c5810 b13 b39 b153 b55 b63

theorem d20633 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b101 : v 101 := u6x0 (d20628 v h) (neg2 b78) (neg2 b2) (neg2 b79) (neg2 b76) b6
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b189 : v 189 := u7x0 (d20631 v h) b41 (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b58 : ¬ v 58 := u3x0 (d20381 v h) (neg2 b57) (neg2 b17)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b81 : ¬ v 81 := u3x1 h.g22.c3098 (neg2 b101) b34
  have b23 : ¬ v 23 := u7x0 (d20632 v h) (neg2 b49) (neg2 b33) (neg2 b57) b153 (neg2 b2) (neg2 b17)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b215 : ¬ v 215 := u3x0 h.g30.c3858 (neg2 b76) b23
  have b251 : ¬ v 251 := u3x0 h.g32.c4090 (neg2 b76) b23
  have b143 : ¬ v 143 := u3x0 h.g25.c3394 (neg2 b76) b23
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b252 : ¬ v 252 := u4x1 (d17304 v h) b93 b251 b250
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d20634 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b101 : v 101 := u6x0 (d20628 v h) (neg2 b78) (neg2 b2) (neg2 b79) (neg2 b76) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b41 : v 41 := u6x0 (d20633 v h) (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b23 : v 23 := u5x3 h.g13.c1452 b20 b77 (neg2 b74) (neg2 b76)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b39 : v 39 := u4x1 (d19581 v h) b13 b47 b189
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b5 : ¬ v 5 := u8x1 (d17711 v h) (neg2 b35) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b71 : v 71 := u5x3 h.g16.c1898 b34 b37 b70 (neg2 b84)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d20635 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b101 : v 101 := u6x0 (d20628 v h) (neg2 b78) (neg2 b2) (neg2 b79) (neg2 b76) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b41 : v 41 := u6x0 (d20633 v h) (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u7x0 (d20634 v h) b189 (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b5 : ¬ v 5 := u8x1 (d17711 v h) (neg2 b35) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b71 : v 71 := u5x3 h.g16.c1898 b34 b37 b70 (neg2 b84)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b12 : v 12 := u5x2 h.g11.c1213 b8 b77 (neg2 b71) b80
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20636 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u4x4 (d19582 v h) b55 b13 b47 b39

theorem d20637 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b41 : v 41 := u6x0 (d20633 v h) (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b189 : v 189 := u6x0 (d20635 v h) (neg2 b78) (neg2 b2) (neg2 b76) b6 b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b23 : ¬ v 23 := u6x0 (d20636 v h) (neg2 b49) (neg2 b33) (neg2 b41) (neg2 b2) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1452 b77 (neg2 b74) b23 (neg2 b76)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  exact u6x6 (d20625 v h) (neg2 b17) (neg2 b49) (neg2 b33) (neg2 b41) b7 (neg2 b20)

theorem d20638 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 13 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b3 : ¬ v 3 := u8x6 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 b101 b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u10x10 (d19017 v h) b154 b156 (neg2 b7) b80 b78 (neg2 b2) b157 (neg2 b158) b77 b101

theorem d20639 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 124 ∨ v 196 ∨ v 19 ∨ v 153 ∨ v 160 ∨ ¬ v 29 ∨ ¬ v 80 ∨ v 189 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 79 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b73 : v 73 := u5x1 h.g14.c1702 b27 b30 (neg2 b79) (neg2 b80)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  exact u10x10 (d20006 v h) (neg2 b76) b125 b161 b197 (neg2 b73) b160 b124 b196 b19 b85

theorem d20640 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 189 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u5x3 h.g13.c1449 b20 b77 (neg2 b74) (neg2 b76)
  have b23 : v 23 := u5x3 h.g13.c1452 b20 b77 (neg2 b74) (neg2 b76)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b101 : v 101 := u7x0 (d20638 v h) b13 b41 (neg2 b2) (neg2 b76) b6 b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b35) (neg2 b39)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b26 : ¬ v 26 := u13x0 (d20639 v h) b124 b196 b19 b153 b160 (neg2 b29) (neg2 b80) b189 b85 (neg2 b2) (neg2 b79) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u6x2 (d17895 v h) b19 (neg2 b163) b85 (neg2 b74) (neg2 b76)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b27 : v 27 := u3x2 h.g26.c3511 (neg2 b161) (neg2 b79)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20641 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 189 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : v 20 := u7x0 (d20640 v h) b189 b41 (neg2 b2) (neg2 b76) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b3 : ¬ v 3 := u8x6 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 b101 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  exact u4x4 (d12032 v h) b7 (neg2 b67) b112 b110

theorem d20642 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 41 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b20 : v 20 := u7x0 (d20640 v h) b189 b41 (neg2 b2) (neg2 b76) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b101 : v 101 := u7x0 (d20641 v h) b189 b41 (neg2 b2) (neg2 b76) b6 b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b71 : ¬ v 71 := u5x4 (d12033 v h) b8 (neg2 b69) b112 b110
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u8x6 (d17479 v h) b19 (neg2 b69) b160 b124 b196 b6 (neg2 b76)
  have b26 : ¬ v 26 := u13x0 (d20639 v h) b124 b196 b19 b153 b160 (neg2 b29) (neg2 b80) b189 b85 (neg2 b2) (neg2 b79) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u6x2 (d17895 v h) b19 (neg2 b163) b85 (neg2 b74) (neg2 b76)
  have b27 : v 27 := u3x2 h.g26.c3511 (neg2 b161) (neg2 b79)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b12 : v 12 := u5x2 h.g11.c1157 b6 (neg2 b69) b75 (neg2 b72)
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20643 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 189 ∨ v 78 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b33 : v 33 := u6x4 (d17590 v h) (neg2 b80) b187 b115 b25 (neg2 b189)
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d20644 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : v 189 := u6x0 (d20642 v h) b41 (neg2 b2) (neg2 b76) b6 b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b101 : ¬ v 101 := u6x0 (d20643 v h) (neg2 b189) b78 (neg2 b76) b6 b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : v 13 := u7x1 (d20638 v h) b101 b41 (neg2 b2) (neg2 b76) b6 b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b20 : v 20 := u5x0 h.g13.c1452 b77 (neg2 b74) b23 (neg2 b76)
  have b3 : ¬ v 3 := u8x6 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 b101 b25
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  exact u5x5 (d18862 v h) b41 b42 (neg2 b189) b3 b101

theorem d20645 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 34 ∨ v 47 ∨ v 13 ∨ v 107 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b41 : v 41 := u5x0 (d20644 v h) (neg2 b2) (neg2 b76) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d20646 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b41 : v 41 := u5x0 (d20644 v h) (neg2 b2) (neg2 b76) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u5x3 h.g13.c1449 b20 b77 (neg2 b74) (neg2 b76)
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b23 : v 23 := u5x3 h.g13.c1452 b20 b77 (neg2 b74) (neg2 b76)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b39 : v 39 := u4x1 (d19581 v h) b13 b47 b189
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b101 : v 101 := u9x0 (d20645 v h) b34 b47 b13 b107 (neg2 b2) (neg2 b76) b6 b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b80 : v 80 := u7x0 (d18165 v h) b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b35) (neg2 b39)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b26 : ¬ v 26 := u13x0 (d20639 v h) b124 b196 b19 b153 b160 (neg2 b29) (neg2 b80) b189 b85 (neg2 b2) (neg2 b79) (neg2 b76)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u6x4 (d16888 v h) (neg2 b82) b34 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u6x2 (d17895 v h) b19 (neg2 b163) b85 (neg2 b74) (neg2 b76)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b27 : v 27 := u3x2 h.g26.c3511 (neg2 b161) (neg2 b79)
  have b44 : v 44 := u3x2 h.g22.c3181 (neg2 b111) (neg2 b87)
  have b72 : v 72 := u8x0 (d16575 v h) (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26 b71
  have b8 : ¬ v 8 := u4x1 h.g3.c283 (neg2 b3) (neg2 b41) (neg2 b44)
  exact u5x5 h.g11.c1226 b8 (neg2 b69) b78 b14 (neg2 b72)

theorem d20647 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 189 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u6x0 (d20646 v h) b189 (neg2 b2) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b41 : v 41 := u5x0 (d20644 v h) (neg2 b2) (neg2 b76) b6 b25
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b153 : ¬ v 153 := u4x1 (d17160 v h) b86 b152 b151
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u7x0 (d20531 v h) b23 b214 b250 b142 b178 (neg2 b76)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b11 : ¬ v 11 := u4x0 h.g1.c138 (neg2 b13) (neg2 b46) (neg2 b47)
  exact u8x8 (d20565 v h) b11 b174 (neg2 b36) (neg2 b20) (neg2 b75) b189 b153 (neg2 b76)

theorem d20648 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b41 : v 41 := u5x0 (d20644 v h) (neg2 b2) (neg2 b76) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b20 : v 20 := u6x0 (d20646 v h) b189 (neg2 b2) (neg2 b76) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b101 : v 101 := u6x0 (d20647 v h) b189 (neg2 b2) (neg2 b76) b6 b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b80 : v 80 := u8x0 (d18153 v h) b78 (neg2 b41) b77 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b26 : ¬ v 26 := u13x0 (d20639 v h) b124 b196 b19 b153 b160 (neg2 b29) (neg2 b80) b189 b85 (neg2 b2) (neg2 b79) (neg2 b76)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u6x4 (d16888 v h) (neg2 b82) b34 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d20649 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 70 ∨ ¬ v 189 ∨ ¬ v 41 ∨ v 78 ∨ ¬ v 17 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u5x3 (d18765 v h) (neg2 b79) (neg2 b189) b33 b25
  have b80 : ¬ v 80 := u6x0 (d17590 v h) b187 b115 b25 b33 (neg2 b189)
  exact u8x8 (d19104 v h) b78 b80 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)

theorem d20650 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u5x0 (d20637 v h) (neg2 b2) (neg2 b76) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : v 41 := u5x0 (d20644 v h) (neg2 b2) (neg2 b76) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b189 : v 189 := u5x0 (d20648 v h) (neg2 b2) (neg2 b76) b6 b25
  have b101 : ¬ v 101 := u6x0 (d20643 v h) (neg2 b189) b78 (neg2 b76) b6 b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b26 : ¬ v 26 := u8x6 (d20584 v h) (neg2 b2) (neg2 b79) (neg2 b76) b160 b124 b196 b106
  have b33 : v 33 := u9x0 (d20649 v h) (neg2 b70) (neg2 b189) (neg2 b41) b78 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b27 : ¬ v 27 := u10x1 (d20562 v h) (neg2 b189) b26 b42 (neg2 b17) (neg2 b79) b110 b3 b6 b25
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : v 266 := u9x6 (d20561 v h) b27 (neg2 b2) (neg2 b79) b110 b124 b196 b106 (neg2 b76)
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d20651 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 78 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b3 : v 3 := u7x0 (d20612 v h) b41 b2 (neg2 b17) (neg2 b26) (neg2 b76) b25
  exact u10x10 (d20586 v h) b41 b2 (neg2 b116) (neg2 b29) (neg2 b79) (neg2 b17) (neg2 b26) b101 (neg2 b3) b25

theorem d20652 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ v 106 ∨ v 2 ∨ ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b41 : v 41 := u7x0 (d20651 v h) (neg2 b78) b2 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b142 : ¬ v 142 := u3x0 h.g25.c3386 (neg2 b74) b23
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b73 : ¬ v 73 := u7x0 (d20531 v h) b23 b214 b250 b142 b178 (neg2 b76)
  exact u3x3 (d17353 v h) b73 b106 b107

theorem d20653 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 106 ∨ v 2 ∨ ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b189 : v 189 := u8x0 (d20652 v h) (neg2 b78) b106 b2 (neg2 b79) (neg2 b74) (neg2 b76) b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d20654 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 78 ∨ v 266 ∨ v 124 ∨ v 196 ∨ v 106 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : ¬ v 3 := u13x9 (d20596 v h) b41 (neg2 b17) b266 b2 (neg2 b79) b78 b124 b196 b101 b106 (neg2 b76) b25
  have b26 : ¬ v 26 := u7x4 (d20612 v h) b3 b41 b2 (neg2 b17) (neg2 b76) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b4 : ¬ v 4 := u9x1 (d19403 v h) b157 b156 b33 (neg2 b34) b2 b41 b3 b101
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d20655 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 189 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b2 : ¬ v 2 := u4x0 (d20650 v h) (neg2 b76) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u7x0 (d20653 v h) b106 b2 (neg2 b79) (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u11x0 (d20654 v h) b78 b266 b124 b196 b106 b2 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b112 : v 112 := u10x2 (d20568 v h) b189 b2 b78 (neg2 b41) b3 b106 (neg2 b76) b6 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  exact u3x3 h.g23.c3221 (neg2 b116) (neg2 b80) b25

theorem d20656 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 153 ∨ ¬ v 80 ∨ v 189 ∨ ¬ v 41 ∨ v 110 ∨ v 2 ∨ ¬ v 17 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b19 : v 19 := u9x5 (d19970 v h) b107 b124 b196 b266 (neg2 b76) b27 b110 b106
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d20657 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b2 : ¬ v 2 := u4x0 (d20650 v h) (neg2 b76) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u7x0 (d20653 v h) b106 b2 (neg2 b79) (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u11x0 (d20654 v h) b78 b266 b124 b196 b106 b2 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b3 : v 3 := u5x0 (d20655 v h) b189 (neg2 b76) b6 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b80 : v 80 := u8x1 (d19104 v h) b78 (neg2 b41) (neg2 b76) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u12x0 (d20656 v h) (neg2 b29) b153 (neg2 b80) b189 (neg2 b41) b110 b2 (neg2 b17) (neg2 b79) (neg2 b76) b6
  exact u7x7 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154

theorem d20658 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u4x0 (d20598 v h) (neg2 b76) b6 b25
  have b79 : v 79 := u4x0 (d20627 v h) (neg2 b76) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b17 : v 17 := u4x2 (d16438 v h) (neg2 b76) b115 (neg2 b74)
  have b2 : ¬ v 2 := u4x0 (d20650 v h) (neg2 b76) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b78 : ¬ v 78 := u7x0 (d20653 v h) b106 b2 (neg2 b79) (neg2 b74) (neg2 b76) b25
  have b41 : v 41 := u11x0 (d20654 v h) b78 b266 b124 b196 b106 b2 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b189 : v 189 := u4x0 (d20657 v h) (neg2 b76) b6 b25
  have b33 : v 33 := u9x0 (d20649 v h) (neg2 b70) (neg2 b189) (neg2 b41) b78 (neg2 b17) (neg2 b79) (neg2 b76) b25
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  exact u4x4 (d17217 v h) b3 b188 b187 (neg2 b189)

theorem d20659 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 22 ∨ v 80 ∨ v 79 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u3x2 (d20378 v h) (neg2 b42) (neg2 b22)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d20660 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 46 ∨ v 71 ∨ v 165 ∨ ¬ v 38 ∨ ¬ v 87 ∨ v 20 ∨ v 72 ∨ v 153 ∨ v 69 ∨ v 167 ∨ ¬ v 26 ∨ v 74 ∨ v 189 ∨ v 85 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b43 : v 43 := u5x0 h.g18.c2306 b45 b74 (neg2 b87) b76
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b168 : v 168 := u5x2 h.g38.c4834 b27 b35 b51 b59
  have b166 : v 166 := u5x4 (d17176 v h) b85 (neg2 b168) b167 b165
  have b75 : ¬ v 75 := u3x1 h.g26.c3543 (neg2 b166) b20
  have b50 : ¬ v 50 := u7x0 (d18542 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b53 : v 53 := u5x1 h.g19.c2628 b51 b74 b75 b76
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  exact u4x4 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b53) (neg2 b54)

theorem d20661 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 184 ∨ v 255 ∨ v 219 ∨ v 24 ∨ v 254 ∨ v 218 ∨ v 148 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b220 : ¬ v 220 := u5x2 (d17267 v h) b24 (neg2 b73) b218 b219
  have b256 : ¬ v 256 := u5x2 (d17315 v h) b24 (neg2 b73) b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d20662 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 101 ∨ v 74 ∨ ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b156 : v 156 := u9x1 (d19365 v h) b157 (neg2 b2) b189 b80 b79 b154 b3 b101
  have b20 : ¬ v 20 := u9x6 (d20599 v h) (neg2 b116) b3 b189 b41 (neg2 b2) b101 b79 b25
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b33 : ¬ v 33 := u4x2 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b38)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b42 : ¬ v 42 := u6x0 (d20659 v h) (neg2 b22) b80 b79 (neg2 b2) b77
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b29 : ¬ v 29 := u17x0 (d20660 v h) (neg2 b46) b71 b165 (neg2 b38) (neg2 b87) b20 b72 b153 b69 b167 (neg2 b26) b74 b189 b85 (neg2 b2) b76
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b47 : ¬ v 47 := u4x3 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b46)
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b73 : ¬ v 73 := u8x0 (d20661 v h) b184 b255 b219 b24 b254 b218 b148
  have b43 : v 43 := u5x0 h.g18.c2255 b73 b74 b47 b76
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d20663 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 72 ∨ ¬ v 22 ∨ v 71 ∨ v 3 ∨ ¬ v 17 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  exact u4x4 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57) (neg2 b62)

theorem d20664 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 3 ∨ ¬ v 115 ∨ v 101 ∨ ¬ v 17 ∨ v 79 ∨ v 41 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u9x6 (d20600 v h) b80 (neg2 b115) b3 b41 (neg2 b2) b101 b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b58 : v 58 := u7x0 (d20663 v h) b72 (neg2 b22) b71 b3 (neg2 b17) b41
  have b62 : ¬ v 62 := u3x2 (d20421 v h) (neg2 b22) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 h.g21.c2998 b60 b77 b62 b79 b80

theorem d20665 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 101 ∨ v 74 ∨ ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b116 : ¬ v 116 := u11x0 (d20662 v h) b101 b74 (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b76 b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b80 : v 80 := u9x0 (d20664 v h) b3 (neg2 b115) b101 (neg2 b17) b79 b41 (neg2 b2) b77
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b73 : v 73 := u11x1 (d20553 v h) b189 (neg2 b2) b67 (neg2 b83) (neg2 b29) (neg2 b80) (neg2 b26) b153 b74 b25
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u9x9 (d20082 v h) b23 (neg2 b73) b180 b143 b215 b251 b250 b214 b142

theorem d20666 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : ¬ v 116 := u11x0 (d20662 v h) b101 b74 (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b76 b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b3 : v 3 := u11x0 (d20665 v h) b101 b74 (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b76 b25
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u11x1 (d20553 v h) b189 (neg2 b2) b67 (neg2 b83) (neg2 b29) (neg2 b80) (neg2 b26) b153 b74 b25
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u9x9 (d20082 v h) b23 (neg2 b73) b180 b143 b215 b251 b250 b214 b142

theorem d20667 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ ¬ v 74 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b20 : ¬ v 20 := u9x6 (d20599 v h) (neg2 b116) b3 b189 b41 (neg2 b2) b101 b79 b25
  exact u5x5 h.g13.c1445 b20 b77 (neg2 b74) b79 b80

theorem d20668 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 74 ∨ ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : ¬ v 116 := u8x0 (d20667 v h) b3 (neg2 b74) b79 b189 b41 (neg2 b2) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b80 : v 80 := u9x0 (d20664 v h) b3 (neg2 b115) b101 (neg2 b17) b79 b41 (neg2 b2) b77
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u5x1 h.g15.c1706 b27 b30 b31 b32
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u9x9 (d20082 v h) b23 (neg2 b73) b180 b143 b215 b251 b250 b214 b142

theorem d20669 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 3 ∨ ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b80 : v 80 := u6x0 (d20574 v h) b79 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b73 : v 73 := u5x1 h.g15.c1706 b27 b30 b31 b32
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  exact u9x9 (d20082 v h) b23 (neg2 b73) b180 b143 b215 b251 b250 b214 b142

theorem d20670 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u9x0 (d20666 v h) (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b3 : v 3 := u9x0 (d20668 v h) (neg2 b74) (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b101 : v 101 := u9x0 (d20669 v h) (neg2 b3) (neg2 b17) b79 b189 b41 (neg2 b78) (neg2 b2) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b115 : v 115 := u8x1 (d18370 v h) b79 b25 b112 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b80 : v 80 := u7x0 (d18224 v h) (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u6x0 (d20629 v h) b189 b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b68 : v 68 := u8x0 (d18024 v h) b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u6x6 (d17171 v h) b6 (neg2 b69) (neg2 b163) b161 b162 b160

theorem d20671 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u8x0 (d20670 v h) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b20 : ¬ v 20 := u9x6 (d20599 v h) (neg2 b116) b3 b189 b41 (neg2 b2) b101 b79 b25
  have b74 : ¬ v 74 := u8x2 (d20667 v h) (neg2 b116) b3 b79 b189 b41 (neg2 b2) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b156 : v 156 := u9x1 (d19365 v h) b157 (neg2 b2) b189 b80 b79 b154 b3 b101
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b42 : ¬ v 42 := u6x0 (d20659 v h) (neg2 b22) b80 b79 (neg2 b2) b77
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4831 b27 b35 b168 (neg2 b199) b59

theorem d20672 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 153 ∨ ¬ v 26 ∨ v 73 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  exact u5x5 h.g14.c1695 b27 b73 (neg2 b78) b31 b76

theorem d20673 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u8x0 (d20670 v h) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b29 : ¬ v 29 := u8x0 (d20672 v h) b153 (neg2 b26) b73 b189 (neg2 b78) (neg2 b2) b76
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b240 : v 240 := u4x3 (d8038 v h) b204 b25 b41
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  exact u5x5 (d17086 v h) (neg2 b240) b36 (neg2 b84) b374 b373

theorem d20674 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 74 ∨ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  exact u6x6 (d19603 v h) b7 b9 (neg2 b21) b153 (neg2 b20) b189

theorem d20675 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 115 ∨ v 66 ∨ ¬ v 20 ∨ ¬ v 12 ∨ v 33 ∨ v 75 ∨ ¬ v 74 ∨ ¬ v 3 ∨ v 17 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b27 : v 27 := u5x0 h.g14.c1689 b73 (neg2 b78) b75 b76
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u12x6 (d18049 v h) b5 (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b76 b41 b189 b17 (neg2 b3)
  have b67 : v 67 := u7x0 (d18026 v h) b66 (neg2 b116) b25 (neg2 b27) (neg2 b35) b33
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b43 : v 43 := u9x0 (d17810 v h) (neg2 b67) (neg2 b116) b5 b41 b75 (neg2 b106) b76 b17
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b32 : ¬ v 32 := u7x0 (d18239 v h) (neg2 b43) (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b29 : ¬ v 29 := u8x0 (d20672 v h) b153 (neg2 b26) b73 b189 (neg2 b78) (neg2 b2) b76
  have b31 : v 31 := u5x3 h.g13.c1580 b25 b29 b66 b32
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c521 (neg2 b27) (neg2 b31) (neg2 b35)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d20676 (v : Nat → Prop) (h : Inputs v) : v 115 ∨ ¬ v 12 ∨ v 33 ∨ ¬ v 74 ∨ ¬ v 3 ∨ v 17 ∨ v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : ¬ v 115 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b75 : ¬ v 75 := u9x0 (d20674 v h) (neg2 b74) b17 b79 b189 b41 (neg2 b78) (neg2 b2) b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b26 : ¬ v 26 := u16x0 (d20675 v h) b115 b66 (neg2 b20) (neg2 b12) b33 b75 (neg2 b74) (neg2 b3) b17 b189 b41 (neg2 b78) (neg2 b2) b76 b25
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d20677 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 67 ∨ ¬ v 83 ∨ v 66 ∨ ¬ v 20 ∨ ¬ v 12 ∨ ¬ v 27 ∨ v 33 ∨ v 75 ∨ ¬ v 74 ∨ ¬ v 3 ∨ v 17 ∨ v 189 ∨ v 41 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b153 : v 153 := u7x5 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b25
  have b35 : v 35 := u12x6 (d18049 v h) b5 (neg2 b20) b25 (neg2 b27) (neg2 b12) b75 b76 b41 b189 b17 (neg2 b3)
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b68 : v 68 := u8x0 (d18024 v h) b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  exact u2x2 (d16341 v h) (neg2 b68) (neg2 b152)

theorem d20678 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 26 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g18.c2348 b44 b77 b46 b79 b80

theorem d20679 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : ¬ v 17 := u8x0 (d20670 v h) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u8x0 (d20671 v h) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b74 : v 74 := u8x0 (d20673 v h) b79 b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b75 : ¬ v 75 := u9x0 (d20674 v h) (neg2 b74) b17 b79 b189 b41 (neg2 b78) (neg2 b2) b25
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b33 : ¬ v 33 := u7x3 (d17768 v h) b75 b41 b76 b6 b73 (neg2 b3)
  have b27 : v 27 := u5x0 h.g14.c1689 b73 (neg2 b78) b75 b76
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b196 : ¬ v 196 := u5x0 (d18055 v h) (neg2 b110) b75 b76 b73
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b115 : v 115 := u13x0 (d20676 v h) (neg2 b12) b33 (neg2 b74) (neg2 b3) b17 b79 b189 b41 (neg2 b78) (neg2 b2) b76 b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b26 : ¬ v 26 := u17x0 (d20677 v h) b67 (neg2 b83) b66 (neg2 b20) (neg2 b12) (neg2 b27) b33 b75 (neg2 b74) (neg2 b3) b17 b189 b41 (neg2 b2) b76 b25
  have b80 : v 80 := u6x0 (d20678 v h) b26 (neg2 b20) b79 (neg2 b2) b77
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b35 : ¬ v 35 := u12x6 (d18025 v h) (neg2 b115) b153 (neg2 b78) b25 (neg2 b27) b75 b76 b41 b33 b189 b17
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b88 : ¬ v 88 := u15x0 (d18057 v h) (neg2 b29) b153 b233 b197 b67 b196 (neg2 b5) (neg2 b27) (neg2 b38) b70 b41 b189 b6 b17
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20680 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ ¬ v 29 ∨ ¬ v 79 ∨ v 189 ∨ v 85 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b73 : v 73 := u8x3 (d20672 v h) (neg2 b29) b153 (neg2 b26) b189 (neg2 b78) (neg2 b2) b76
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3412 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b15 : v 15 := u6x1 (d18435 v h) (neg2 b79) b218 b184 b254 b32
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b148 : ¬ v 148 := u5x2 (d17154 v h) b24 (neg2 b73) b147 b146
  exact u8x8 (d20661 v h) (neg2 b73) b184 b255 b219 b24 b254 b218 b148

theorem d20681 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 226 ∨ v 158 ∨ v 228 ∨ v 26 ∨ v 153 ∨ v 80 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20682 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 158 ∨ v 26 ∨ v 153 ∨ ¬ v 79 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b20 : v 20 := u14x0 (d20681 v h) b226 b158 b228 b26 b153 b80 (neg2 b84) (neg2 b29) b189 (neg2 b78) (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b71 : v 71 := u8x7 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) (neg2 b35) b26
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  exact u4x4 (d7892 v h) b76 (neg2 b67) b11 b5

theorem d20683 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b226 : v 226 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b93 : v 93 := u2x1 h.g31.c3922 (neg2 b226)
  have b4 : v 4 := u3x2 h.g31.c3924 (neg2 b226) (neg2 b69)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b58 : v 58 := u3x2 h.g22.c3101 (neg2 b101) (neg2 b93)
  exact u4x4 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b57) (neg2 b58)

theorem d20684 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 12 ∨ v 230 ∨ v 193 ∨ ¬ v 20 ∨ v 158 ∨ v 192 ∨ v 26 ∨ v 153 ∨ v 162 ∨ v 80 ∨ ¬ v 29 ∨ v 189 ∨ v 85 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b11 : v 11 := u4x3 (d7919 v h) b80 b7 (neg2 b67)
  have b4 : ¬ v 4 := u4x2 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b12)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b5 : ¬ v 5 := u6x2 (d17710 v h) (neg2 b29) (neg2 b35) (neg2 b27) b153 b189
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20685 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ v 153 ∨ v 189 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  exact u6x6 (d19603 v h) b7 b9 (neg2 b21) b153 (neg2 b20) b189

theorem d20686 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b79 : v 79 := u7x0 (d20679 v h) b189 b41 (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u9x0 (d20680 v h) b153 (neg2 b29) (neg2 b79) b189 b85 (neg2 b78) (neg2 b2) b76
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b17 : ¬ v 17 := u10x0 (d20682 v h) b158 b26 b153 (neg2 b79) b189 (neg2 b78) (neg2 b2) b6 b25
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b20 : v 20 := u14x0 (d20681 v h) b226 b158 b228 b26 b153 b80 (neg2 b84) (neg2 b29) b189 (neg2 b78) (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b67 : v 67 := u5x3 h.g12.c1337 b17 b21 (neg2 b74) b68
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  exact u17x17 (d20684 v h) (neg2 b67) (neg2 b12) b230 b193 (neg2 b20) b158 b192 b26 b153 b162 b80 (neg2 b29) b189 b85 (neg2 b78) (neg2 b2) b6

theorem d20687 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 101 ∨ ¬ v 17 ∨ v 79 ∨ ¬ v 189 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42) (neg2 b44)

theorem d20688 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 79 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b189 : v 189 := u6x0 (d20686 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u7x0 (d20687 v h) b101 (neg2 b17) b79 (neg2 b189) b41 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b3 : ¬ v 3 := u11x7 (d19266 v h) (neg2 b115) (neg2 b80) b41 (neg2 b29) (neg2 b189) (neg2 b26) (neg2 b17) b25 (neg2 b70) b74
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b112 : v 112 := u7x4 (d19381 v h) (neg2 b44) (neg2 b2) (neg2 b42) (neg2 b4) b111 (neg2 b70)
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  exact u3x3 h.g22.c3185 (neg2 b112) (neg2 b68) b7

theorem d20689 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 74 ∨ ¬ v 17 ∨ v 79 ∨ ¬ v 189 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : v 101 := u7x1 (d20687 v h) b80 (neg2 b17) b79 (neg2 b189) b41 b25
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d18224 v h) b80 (neg2 b20) b25 b79 (neg2 b69) (neg2 b17) (neg2 b3)

theorem d20690 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 101 ∨ v 67 ∨ ¬ v 29 ∨ ¬ v 26 ∨ v 111 ∨ ¬ v 44 ∨ ¬ v 189 ∨ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b112 : v 112 := u7x4 (d19381 v h) (neg2 b44) (neg2 b2) (neg2 b42) (neg2 b4) b111 (neg2 b70)
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  exact u3x3 h.g22.c3185 (neg2 b112) (neg2 b68) b7

theorem d20691 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ ¬ v 33 ∨ v 67 ∨ ¬ v 91 ∨ ¬ v 115 ∨ ¬ v 29 ∨ ¬ v 74 ∨ ¬ v 17 ∨ ¬ v 26 ∨ v 111 ∨ ¬ v 189 ∨ v 41 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b3 : v 3 := u10x0 (d20690 v h) b101 b67 (neg2 b29) (neg2 b26) b111 (neg2 b44) (neg2 b189) b41 (neg2 b2)
  have b110 : ¬ v 110 := u5x0 (d14912 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b107 : v 107 := u6x0 (d19449 v h) b111 b110 (neg2 b2) (neg2 b26) b106
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d20692 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 26 ∨ v 79 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b189 : v 189 := u6x0 (d20686 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u9x0 (d20688 v h) (neg2 b17) (neg2 b26) b79 b41 (neg2 b78) (neg2 b2) b6 b25
  have b80 : v 80 := u7x0 (d20689 v h) (neg2 b74) (neg2 b17) b79 (neg2 b189) b41 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b87 : ¬ v 87 := u3x1 h.g28.c3679 (neg2 b187) b41
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b101 : v 101 := u15x0 (d20691 v h) (neg2 b33) b67 (neg2 b91) (neg2 b115) (neg2 b29) (neg2 b74) (neg2 b17) (neg2 b26) b111 (neg2 b189) b41 (neg2 b2) b6 b25
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 h.g38.c4916 b7 b36 b153 b52 b60

theorem d20693 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 79 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b189 : v 189 := u6x0 (d20686 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b17 : ¬ v 17 := u8x0 (d20692 v h) (neg2 b26) b79 b41 (neg2 b78) (neg2 b2) b6 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  exact u6x6 (d10590 v h) b19 (neg2 b189) b5 (neg2 b163) b17 (neg2 b235)

theorem d20694 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b189 : v 189 := u6x0 (d20686 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b26 : ¬ v 26 := u7x0 (d20693 v h) b79 b41 (neg2 b78) (neg2 b2) b6 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b80 : v 80 := u6x0 (d20678 v h) b26 (neg2 b20) b79 (neg2 b2) b77
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b87 : ¬ v 87 := u3x1 h.g28.c3679 (neg2 b187) b41
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  exact u2x2 (d12718 v h) b261 b158

theorem d20696 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 17 ∨ v 153 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  exact u4x4 (d19532 v h) b38 b11 b153 b54

theorem d20697 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 21 ∨ v 153 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 57 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : ¬ v 23 := u7x0 (d20632 v h) (neg2 b49) (neg2 b33) (neg2 b57) b153 (neg2 b2) (neg2 b17)
  have b22 : ¬ v 22 := u6x0 (d20696 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) (neg2 b2)
  have b20 : v 20 := u5x0 h.g13.c1514 b21 b22 b23 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u5x5 h.g38.c4916 b7 b36 b153 b52 b60

theorem d20698 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 189 ∨ v 41 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b17 : ¬ v 17 := u8x0 (d20697 v h) b21 b153 (neg2 b49) (neg2 b33) b80 (neg2 b57) (neg2 b2)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b28 : v 28 := u6x2 (d16717 v h) (neg2 b189) b41 b25 b17 (neg2 b79)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u4x4 (d16910 v h) b274 b275 (neg2 b240) b7

theorem d20699 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u6x0 (d20686 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b79 : v 79 := u6x0 (d20694 v h) b41 (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b26 : ¬ v 26 := u11x0 (d20698 v h) b153 (neg2 b49) (neg2 b33) b80 (neg2 b29) (neg2 b79) (neg2 b189) b41 (neg2 b2) b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b17 : ¬ v 17 := u3x1 (d20383 v h) (neg2 b49) (neg2 b50)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b28 : v 28 := u6x2 (d16717 v h) (neg2 b189) b41 b25 b17 (neg2 b79)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b75 : v 75 := u6x3 (d14788 v h) b6 (neg2 b57) b76 (neg2 b33) b73
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b28) (neg2 b29)
  exact u4x4 (d16373 v h) b21 (neg2 b75) b17 (neg2 b74)

theorem d20700 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 157 ∨ v 72 ∨ v 3 ∨ v 106 ∨ ¬ v 17 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b154 : v 154 := u5x1 (d16636 v h) b4 b157 (neg2 b71) b3
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  exact u4x4 (d17358 v h) b106 b107 (neg2 b85) b43

theorem d20701 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 254 ∨ v 218 ∨ ¬ v 37 ∨ ¬ v 73 ∨ v 34 ∨ v 3 ∨ v 74 ∨ ¬ v 17 ∨ v 80 ∨ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b20 : v 20 := u12x0 (d20700 v h) b157 b72 b3 b106 (neg2 b17) b80 b79 (neg2 b41) (neg2 b2) b6 b77
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b75 : v 75 := u5x3 h.g11.c1165 b6 b10 b74 b76
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b148 : ¬ v 148 := u5x2 (d17154 v h) b24 (neg2 b73) b147 b146
  have b184 : ¬ v 184 := u5x2 (d17211 v h) b24 (neg2 b73) b182 b183
  exact u8x8 (d20661 v h) (neg2 b73) b184 b255 b219 b24 b254 b218 b148

theorem d20702 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 38 ∨ v 228 ∨ v 156 ∨ v 71 ∨ ¬ v 37 ∨ v 21 ∨ v 3 ∨ v 86 ∨ ¬ v 70 ∨ ¬ v 17 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b88 : ¬ v 88 := u5x4 h.g17.c2187 b42 b69 b46 b71
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b15 : ¬ v 15 := u4x1 h.g1.c134 (neg2 b7) (neg2 b44) (neg2 b48)
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b194 : ¬ v 194 := u5x2 (d11181 v h) b4 (neg2 b72) b3 b12
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b122 : v 122 := u5x1 h.g41.c5522 b12 b46 b194 b230
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b267 : ¬ v 267 := u8x0 (d18436 v h) b15 (neg2 b72) (neg2 b158) b274 b21 b4 b6
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d20703 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 74 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b73 : v 73 := u8x3 (d20672 v h) (neg2 b29) b153 (neg2 b26) b189 (neg2 b78) (neg2 b2) b76
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b116 : ¬ v 116 := u17x0 (d20701 v h) b254 b218 (neg2 b37) (neg2 b73) b34 b3 b74 (neg2 b17) b80 b189 b79 (neg2 b41) (neg2 b2) b76 b6 b77
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b38 : v 38 := u9x0 (d18843 v h) b71 (neg2 b8) b80 (neg2 b37) b79 b34 b3 b77
  have b20 : v 20 := u17x0 (d20702 v h) (neg2 b38) b228 b156 b71 (neg2 b37) b21 b3 b86 (neg2 b70) (neg2 b17) b80 b79 (neg2 b41) (neg2 b2) b6 b77
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b40 : ¬ v 40 := u4x3 h.g3.c274 (neg2 b8) (neg2 b16) (neg2 b36)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d20704 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 20 ∨ v 34 ∨ v 3 ∨ v 106 ∨ ¬ v 17 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  exact u12x12 (d20700 v h) b20 b157 b72 b3 b106 (neg2 b17) b80 b79 (neg2 b41) (neg2 b2) b6 b77

theorem d20705 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 74 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u11x0 (d20703 v h) b74 (neg2 b17) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b30 : ¬ v 30 := u3x0 (d20409 v h) (neg2 b26) (neg2 b22)
  have b116 : ¬ v 116 := u12x0 (d20704 v h) b20 b34 b3 b106 (neg2 b17) b80 b79 (neg2 b41) (neg2 b2) b6 b77
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b32 : v 32 := u5x4 h.g14.c1592 b25 b29 b30 b67
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  exact u6x6 (d18840 v h) (neg2 b32) (neg2 b31) (neg2 b26) (neg2 b2) b189 b153

theorem d20706 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 218 ∨ v 254 ∨ ¬ v 36 ∨ v 29 ∨ v 153 ∨ v 182 ∨ ¬ v 8 ∨ v 74 ∨ v 81 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b34 : ¬ v 34 := u7x4 (d19359 v h) b76 (neg2 b2) (neg2 b26) b74 b189 b153
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b14 : ¬ v 14 := u4x1 h.g3.c273 (neg2 b8) (neg2 b36) (neg2 b39)
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b73 : v 73 := u5x1 h.g10.c1126 b6 (neg2 b70) b14 b76
  have b184 : v 184 := u8x1 (d20661 v h) (neg2 b73) b255 b219 b24 b254 b218 b148
  exact u5x5 (d17211 v h) b24 (neg2 b73) (neg2 b184) b182 b183

theorem d20707 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b3 : ¬ v 3 := u6x4 (d20574 v h) b80 b79 (neg2 b17) (neg2 b70) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : ¬ v 29 := u11x0 (d20703 v h) b74 (neg2 b17) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b20 : v 20 := u11x0 (d20705 v h) b74 (neg2 b17) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b68 : v 68 := u16x0 (d20706 v h) b218 b254 (neg2 b36) b29 b153 b182 (neg2 b8) b74 b81 (neg2 b26) b189 (neg2 b78) (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : v 27 := u5x0 h.g15.c1740 b29 b74 b31 b76
  exact u7x7 (d18985 v h) (neg2 b27) b189 b67 (neg2 b26) (neg2 b2) b153 b25

theorem d20708 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 72 ∨ v 3 ∨ v 68 ∨ v 153 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 11 ∨ v 58 ∨ v 80 ∨ v 189 ∨ v 79 ∨ ¬ v 41 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b39 : ¬ v 39 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36)
  have b38 : v 38 := u9x0 (d18843 v h) b71 (neg2 b8) b80 (neg2 b37) b79 b34 b3 b77
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  have b13 : v 13 := u4x0 (d19536 v h) b39 b189 b153
  have b57 : ¬ v 57 := u4x2 h.g8.c733 (neg2 b41) (neg2 b46) (neg2 b62)
  have b61 : ¬ v 61 := u4x2 h.g8.c695 (neg2 b37) (neg2 b38) (neg2 b62)
  have b63 : ¬ v 63 := u4x3 h.g2.c194 (neg2 b11) (neg2 b13) (neg2 b62)
  exact u5x5 h.g20.c2797 b57 b61 b66 b63 b68

theorem d20709 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 116 ∨ v 153 ∨ v 34 ∨ v 182 ∨ ¬ v 36 ∨ ¬ v 46 ∨ v 66 ∨ ¬ v 11 ∨ v 50 ∨ v 58 ∨ v 33 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b37 : ¬ v 37 := u16x0 (d20708 v h) b72 b3 b68 b153 b34 (neg2 b36) (neg2 b46) b66 (neg2 b11) b58 b80 b189 b79 (neg2 b41) b77
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b83 : ¬ v 83 := u5x3 h.g15.c1820 b33 b37 b66 (neg2 b84)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b14 : ¬ v 14 := u4x1 h.g3.c273 (neg2 b8) (neg2 b36) (neg2 b39)
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b73 : v 73 := u5x1 h.g10.c1126 b6 (neg2 b70) b14 b76
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b75 : v 75 := u5x3 h.g15.c1743 b27 b29 (neg2 b78) b76
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  exact u8x8 (d20661 v h) (neg2 b73) b184 b255 b219 b24 b254 b218 b148

theorem d20710 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 17 ∨ v 79 ∨ v 80 ∨ ¬ v 41 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : ¬ v 8 := u7x3 (d15480 v h) (neg2 b41) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b12 : ¬ v 12 := u7x1 (d15471 v h) (neg2 b41) b80 b79 b77 (neg2 b3) (neg2 b17)
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d20711 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 67 ∨ v 214 ∨ v 250 ∨ ¬ v 8 ∨ v 3 ∨ v 178 ∨ ¬ v 20 ∨ ¬ v 74 ∨ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b75 : v 75 := u5x3 h.g11.c1174 b6 b10 (neg2 b70) b76
  have b14 : v 14 := u5x3 h.g11.c1180 b6 b10 (neg2 b70) b76
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b24 : ¬ v 24 := u4x3 h.g2.c218 (neg2 b8) (neg2 b16) (neg2 b20)
  have b15 : ¬ v 15 := u4x1 h.g0.c28 (neg2 b13) (neg2 b14) (neg2 b16)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d20712 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : v 74 := u10x0 (d20707 v h) (neg2 b17) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b50 : ¬ v 50 := u6x0 (d20464 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b58 : ¬ v 58 := u6x1 (d20457 v h) (neg2 b20) (neg2 b2) b79 b77 b80
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b86 : ¬ v 86 := u5x2 h.g18.c2339 b44 b77 b79 b80
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b116 : ¬ v 116 := u22x1 (d20709 v h) b3 b153 b34 b182 (neg2 b36) (neg2 b46) b66 (neg2 b11) b50 b58 b33 b80 (neg2 b26) b189 b79 (neg2 b41) (neg2 b78) (neg2 b2) b76 b6 b77
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b10 : v 10 := u11x0 (d20711 v h) b67 b214 b250 (neg2 b8) b3 b178 (neg2 b20) (neg2 b74) b76 b6
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b31 : v 31 := u5x3 h.g15.c1749 b27 b29 (neg2 b78) b76
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d20713 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b153 : v 153 := u10x0 (d20712 v h) (neg2 b17) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  exact u2x2 (d12924 v h) b3 (neg2 b153)

theorem d20714 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u9x0 (d20713 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b29 : ¬ v 29 := u8x0 (d20672 v h) b153 (neg2 b26) b73 b189 (neg2 b78) (neg2 b2) b76
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b32 : ¬ v 32 := u9x0 (d18995 v h) b189 b68 (neg2 b67) b29 (neg2 b26) (neg2 b2) b153 b25
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b34 : ¬ v 34 := u4x2 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b39)
  have b36 : ¬ v 36 := u4x2 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b39)
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b220 : ¬ v 220 := u3x1 h.g45.c6486 (neg2 b267) b24
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b256 : ¬ v 256 := u3x1 h.g49.c6825 (neg2 b308) b16
  exact u4x4 (d17083 v h) b256 (neg2 b84) b374 b373

theorem d20715 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 29 ∨ ¬ v 3 ∨ v 17 ∨ v 80 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b43 : v 43 := u7x2 (d18087 v h) b76 b74 (neg2 b41) b6 b73 (neg2 b3)
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b46 : v 46 := u7x1 (d17953 v h) b80 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b49 : ¬ v 49 := u8x0 (d17937 v h) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  exact u3x3 (d20413 v h) (neg2 b7) (neg2 b20) (neg2 b2)

theorem d20716 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u9x0 (d20714 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b17 : ¬ v 17 := u9x0 (d20713 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : ¬ v 29 := u8x0 (d20672 v h) b153 (neg2 b26) b73 b189 (neg2 b78) (neg2 b2) b76
  have b74 : v 74 := u10x0 (d20715 v h) b29 (neg2 b3) b17 b80 b79 (neg2 b78) (neg2 b2) b6 b25
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b27 : v 27 := u5x0 h.g14.c1689 b73 (neg2 b78) b75 b76
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  exact u4x4 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d20717 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 153 ∨ ¬ v 3 ∨ v 73 ∨ v 80 ∨ v 79 ∨ ¬ v 41 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b49 : v 49 := u4x2 (d8037 v h) b25 b57 (neg2 b153)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b46 : v 46 := u7x1 (d17953 v h) b80 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)
  exact u8x8 (d17937 v h) (neg2 b49) (neg2 b8) (neg2 b46) b80 b77 (neg2 b41) b79 (neg2 b3)

theorem d20718 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u9x0 (d20713 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b3 : v 3 := u9x0 (d20714 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b153 : v 153 := u9x0 (d20716 v h) b80 (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b74 : v 74 := u9x0 (d20717 v h) (neg2 b153) (neg2 b3) b73 b80 b79 (neg2 b41) b6 b25
  have b20 : v 20 := u5x0 h.g13.c1445 b77 (neg2 b74) b79 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b272 : ¬ v 272 := u3x0 h.g46.c6525 (neg2 b248) b30
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b29 : v 29 := u6x1 (d16983 v h) (neg2 b244) b315 (neg2 b78) b314 b313
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  exact u3x3 (d20403 v h) (neg2 b26) (neg2 b29) (neg2 b21)

theorem d20719 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 26 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : v 73 := u8x3 (d20672 v h) (neg2 b29) b153 (neg2 b26) b189 (neg2 b78) (neg2 b2) b76
  have b31 : ¬ v 31 := u6x0 (d18973 v h) (neg2 b29) b189 (neg2 b26) (neg2 b2) b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b142 : ¬ v 142 := u3x0 h.g25.c3387 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b180 : v 180 := u9x2 (d20082 v h) b23 (neg2 b73) b143 b215 b251 b250 b214 b142
  exact u5x5 (d17205 v h) b23 (neg2 b73) (neg2 b180) b178 b179

theorem d20720 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 17 ∨ ¬ v 33 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u4x4 (d19516 v h) b40 b15 b48 b189

theorem d20721 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 33 ∨ v 21 ∨ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b24 : ¬ v 24 := u6x0 (d20720 v h) (neg2 b17) (neg2 b33) b189 (neg2 b41) (neg2 b2)
  have b20 : v 20 := u5x0 h.g13.c1510 b21 b22 b79 b24
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u4x4 (d19563 v h) b7 b36 b44 b189

theorem d20722 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b80 : v 80 := u8x0 (d20718 v h) (neg2 b26) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b153 : v 153 := u8x0 (d20719 v h) (neg2 b29) (neg2 b80) (neg2 b26) b189 (neg2 b78) (neg2 b2) b76
  have b151 : v 151 := u5x4 (d17164 v h) b25 (neg2 b78) (neg2 b153) b152
  have b33 : v 33 := u3x2 h.g25.c3446 (neg2 b151) (neg2 b83)
  have b17 : ¬ v 17 := u7x0 (d20721 v h) (neg2 b33) b21 b189 b79 (neg2 b41) (neg2 b2)
  have b75 : ¬ v 75 := u3x1 h.g25.c3444 (neg2 b151) b17
  exact u6x6 (d17867 v h) b75 (neg2 b153) (neg2 b41) (neg2 b33) b76 b17

theorem d20723 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 67 ∨ ¬ v 83 ∨ v 229 ∨ v 193 ∨ v 157 ∨ ¬ v 29 ∨ v 152 ∨ v 7 ∨ v 26 ∨ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 78 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b68 : v 68 := u8x0 (d18024 v h) b66 b67 (neg2 b83) b25 (neg2 b27) (neg2 b35) b33
  have b10 : v 10 := u5x0 h.g40.c5233 b37 b158 b194 b230
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b72 : v 72 := u5x4 h.g16.c1900 b34 b37 b70 (neg2 b83)
  have b11 : v 11 := u4x3 (d7917 v h) b79 b7 (neg2 b68)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u5x5 h.g11.c1211 b8 b77 b12 b79 (neg2 b72)

theorem d20724 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u7x0 (d20722 v h) b189 b79 (neg2 b78) (neg2 b2) b6 b25
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b80 : v 80 := u6x0 (d20678 v h) b26 (neg2 b20) b79 (neg2 b2) b77
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b17 : ¬ v 17 := u16x0 (d20723 v h) b67 (neg2 b83) b229 b193 b157 (neg2 b29) b152 b7 b26 b189 b79 (neg2 b41) (neg2 b78) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b57 : ¬ v 57 := u8x0 (d17709 v h) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b153 : ¬ v 153 := u4x3 (d8037 v h) b25 b57 b49
  have b36 : v 36 := u4x3 (d19600 v h) (neg2 b168) b7 b189
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b36)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d20725 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 80 ∨ ¬ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u9x6 (d20609 v h) b80 (neg2 b189) (neg2 b41) (neg2 b158) (neg2 b2) (neg2 b17) b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b71 : v 71 := u5x3 h.g17.c2186 b42 b69 b46 b72
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b336 : v 336 := u6x4 (d17016 v h) b4 (neg2 b158) (neg2 b71) b335 b333
  have b14 : ¬ v 14 := u4x1 h.g3.c301 (neg2 b8) (neg2 b44) (neg2 b47)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b252 : v 252 := u2x1 h.g51.c7050 (neg2 b336)
  exact u3x3 h.g49.c6824 (neg2 b308) (neg2 b252) b14

theorem d20726 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 189 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u7x0 (d20725 v h) b80 (neg2 b189) b79 (neg2 b41) (neg2 b2) b77
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b26 : v 26 := u6x1 (d20678 v h) b80 (neg2 b20) b79 (neg2 b2) b77
  have b28 : ¬ v 28 := u3x0 (d20410 v h) (neg2 b26) (neg2 b20)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b29 : v 29 := u6x1 (d16983 v h) (neg2 b244) b315 (neg2 b78) b314 b313
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  exact u3x3 (d20403 v h) (neg2 b26) (neg2 b29) (neg2 b21)

theorem d20727 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u4x4 (d19533 v h) b56 b40 b153 b15

theorem d20728 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  exact u6x6 (d20625 v h) (neg2 b17) (neg2 b49) (neg2 b33) (neg2 b41) b7 (neg2 b20)

theorem d20729 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 79 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u6x0 (d20696 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) (neg2 b2)
  have b24 : ¬ v 24 := u6x0 (d20727 v h) b153 (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b2)
  exact u5x5 h.g13.c1456 b20 b77 b22 b79 b24

theorem d20730 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 80 ∨ ¬ v 189 ∨ ¬ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b256 : v 256 := u5x0 (d17076 v h) b371 b369 (neg2 b80) b370
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b32 : v 32 := u6x1 (d16981 v h) (neg2 b256) b315 (neg2 b78) b314 b313
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  have b7 : v 7 := u4x3 (d16910 v h) b274 b275 (neg2 b240)
  exact u4x4 h.g0.c78 (neg2 b7) (neg2 b15) (neg2 b28) (neg2 b32)

theorem d20731 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 153 ∨ ¬ v 33 ∨ ¬ v 49 ∨ v 79 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u6x0 (d20728 v h) (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b41) (neg2 b2)
  exact u8x8 (d20729 v h) b153 b20 (neg2 b17) (neg2 b33) (neg2 b49) b79 (neg2 b2) b77

theorem d20732 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b189 : v 189 := u6x0 (d20724 v h) b79 (neg2 b78) (neg2 b2) b6 b25
  have b80 : v 80 := u7x0 (d20726 v h) (neg2 b189) b79 (neg2 b41) (neg2 b78) (neg2 b2) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b153 : ¬ v 153 := u5x0 (d20730 v h) (neg2 b80) (neg2 b189) (neg2 b78) b25
  have b17 : ¬ v 17 := u8x0 (d20731 v h) b153 (neg2 b33) (neg2 b49) b79 (neg2 b41) (neg2 b2) b77
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u3x1 h.g28.c3676 (neg2 b187) b17
  exact u6x6 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 b75 (neg2 b33)

theorem d20733 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 254 ∨ v 255 ∨ ¬ v 73 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 (d17313 v h) (neg2 b256) b254 b255
  have b24 : v 24 := u5x0 (d17315 v h) (neg2 b73) (neg2 b256) b254 b255
  exact u3x3 (d20393 v h) (neg2 b2) (neg2 b24) (neg2 b15)

theorem d20734 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 218 ∨ v 219 ∨ ¬ v 85 ∨ ¬ v 73 ∨ ¬ v 17 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u5x1 (d17268 v h) (neg2 b85) (neg2 b220) b218 b219
  have b24 : v 24 := u5x0 (d17267 v h) (neg2 b73) (neg2 b220) b218 b219
  exact u4x4 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41) (neg2 b48)

theorem d20735 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 84 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 41 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : v 73 := u8x3 (d20672 v h) (neg2 b29) b153 (neg2 b26) b189 (neg2 b78) (neg2 b2) b76
  have b85 : v 85 := u9x5 (d20680 v h) (neg2 b26) b153 (neg2 b29) (neg2 b79) b189 (neg2 b78) (neg2 b2) b76
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b256 : ¬ v 256 := u5x0 (d20733 v h) b254 b255 (neg2 b73) (neg2 b2)
  have b220 : ¬ v 220 := u7x0 (d20734 v h) b218 b219 (neg2 b85) (neg2 b73) (neg2 b17) (neg2 b41)
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b373 : v 373 := u4x3 (d17083 v h) b256 (neg2 b84) b374
  have b184 : v 184 := u2x1 h.g55.c7357 (neg2 b373)
  have b24 : v 24 := u5x0 (d17211 v h) (neg2 b73) (neg2 b184) b182 b183
  have b15 : v 15 := u4x0 (d17209 v h) (neg2 b184) b182 b183
  exact u3x3 (d20393 v h) (neg2 b2) (neg2 b24) (neg2 b15)

theorem d20736 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 34 ∨ v 153 ∨ v 189 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  exact u3x3 (d20400 v h) (neg2 b39) (neg2 b23) (neg2 b34)

theorem d20737 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : ¬ v 26 := u11x0 (d20735 v h) b153 (neg2 b17) b189 (neg2 b84) (neg2 b29) (neg2 b79) (neg2 b41) (neg2 b78) (neg2 b2) b76
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b158 : v 158 := u10x1 (d20682 v h) (neg2 b17) b26 b153 (neg2 b79) b189 (neg2 b78) (neg2 b2) b6 b25
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  exact u4x4 (d19599 v h) b7 b36 b189 b153

theorem d20738 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  exact u4x4 (d19581 v h) b13 b39 b47 b189

theorem d20739 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 17 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  exact u4x4 (d19563 v h) b7 b36 b44 b189

theorem d20740 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u7x0 (d20737 v h) (neg2 b17) b189 (neg2 b78) (neg2 b2) b6 b25
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b23 : ¬ v 23 := u6x0 (d20738 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b20 : ¬ v 20 := u6x0 (d20739 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d20741 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 153 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b17 : ¬ v 17 := u6x0 (d20740 v h) b189 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b26 : ¬ v 26 := u8x2 (d20672 v h) (neg2 b29) b153 b73 b189 (neg2 b78) (neg2 b2) b76
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b158 : v 158 := u14x2 (d20681 v h) b20 b226 b228 b26 b153 b80 (neg2 b84) (neg2 b29) b189 (neg2 b78) (neg2 b2) b6 b25
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d20742 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u6x0 (d20740 v h) b189 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b26 : ¬ v 26 := u8x2 (d20672 v h) (neg2 b29) b153 b73 b189 (neg2 b78) (neg2 b2) b76
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b20 : v 20 := u7x0 (d20741 v h) b153 b189 (neg2 b78) (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b23 : v 23 := u5x3 h.g12.c1343 b17 b21 (neg2 b74) b68
  have b39 : ¬ v 39 := u4x3 h.g5.c413 (neg2 b20) (neg2 b23) (neg2 b36)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d20743 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 75 ∨ ¬ v 199 ∨ v 274 ∨ v 302 ∨ ¬ v 27 ∨ v 17 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : v 66 := u5x2 h.g12.c1331 b17 b21 (neg2 b75) b68
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b244 : ¬ v 244 := u5x0 (d16958 v h) b9 (neg2 b66) b302 b303
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d20744 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u6x0 (d20740 v h) b189 (neg2 b78) (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : v 27 := u5x0 h.g14.c1692 b73 (neg2 b78) (neg2 b79) b76
  have b153 : v 153 := u6x0 (d20742 v h) b189 (neg2 b78) (neg2 b2) b6 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b302 : ¬ v 302 := u2x0 (d12942 v h) (neg2 b153)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b152 : v 152 := u5x3 (d17164 v h) b25 (neg2 b78) (neg2 b153) b151
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b33 : v 33 := u3x2 h.g25.c3454 (neg2 b152) (neg2 b84)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b75 : v 75 := u6x0 (d17867 v h) (neg2 b153) (neg2 b41) (neg2 b33) b76 b17
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u10x0 (d20743 v h) (neg2 b75) (neg2 b199) b274 b302 (neg2 b27) b17 b68 (neg2 b29) (neg2 b2)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b20 : v 20 := u5x0 h.g13.c1448 b77 (neg2 b74) (neg2 b75) b80
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b45 : v 45 := u4x1 (d19515 v h) b37 b9 b189
  have b44 : v 44 := u4x2 (d19563 v h) b7 b36 b189
  exact u4x4 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d20745 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 153 ∨ ¬ v 49 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b23 : ¬ v 23 := u6x0 (d20636 v h) (neg2 b49) (neg2 b33) (neg2 b41) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u6x0 (d20728 v h) (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b41) (neg2 b2)
  have b22 : ¬ v 22 := u6x0 (d20696 v h) (neg2 b17) b153 (neg2 b49) (neg2 b33) (neg2 b2)
  exact u5x5 h.g13.c1460 b20 b77 b22 b23 b80

theorem d20746 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 244 ∨ v 302 ∨ ¬ v 75 ∨ v 17 ∨ v 303 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b66 : v 66 := u5x2 h.g12.c1331 b17 b21 (neg2 b75) b68
  exact u5x5 (d16958 v h) (neg2 b244) b9 (neg2 b66) b302 b303

theorem d20747 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b189 : v 189 := u5x0 (d20744 v h) (neg2 b78) (neg2 b2) b6 b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b27 : v 27 := u5x0 h.g14.c1692 b73 (neg2 b78) (neg2 b79) b76
  have b75 : v 75 := u6x4 (d14793 v h) (neg2 b49) (neg2 b41) b73 b76 (neg2 b33)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b302 : ¬ v 302 := u3x0 h.g48.c6773 (neg2 b168) b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b26 : ¬ v 26 := u9x0 (d20746 v h) (neg2 b244) b302 (neg2 b75) b17 b303 b68 (neg2 b29) (neg2 b2)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b42 : ¬ v 42 := u4x1 h.g8.c701 (neg2 b41) (neg2 b49) (neg2 b50)
  have b19 : ¬ v 19 := u4x0 h.g4.c379 (neg2 b21) (neg2 b27) (neg2 b29)
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b162 : v 162 := u7x3 (d17724 v h) b19 (neg2 b163) (neg2 b75) b6 (neg2 b74) (neg2 b69)
  exact u2x2 h.g26.c3515 (neg2 b162) b88

theorem d20748 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u5x0 (d20699 v h) (neg2 b78) (neg2 b2) b6 b25
  have b79 : v 79 := u5x0 (d20732 v h) (neg2 b78) (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b189 : v 189 := u5x0 (d20744 v h) (neg2 b78) (neg2 b2) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b17 : v 17 := u5x0 (d20747 v h) (neg2 b78) (neg2 b2) b6 b25
  have b23 : ¬ v 23 := u6x0 (d20636 v h) (neg2 b49) (neg2 b33) (neg2 b41) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u6x0 (d20728 v h) (neg2 b17) (neg2 b33) (neg2 b49) (neg2 b41) (neg2 b2)
  have b153 : v 153 := u8x1 (d20745 v h) (neg2 b17) (neg2 b49) (neg2 b33) b80 (neg2 b41) (neg2 b2) b77
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  exact u4x4 (d16913 v h) b274 b275 (neg2 b248) b11

theorem d20749 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 84 ∨ ¬ v 37 ∨ ¬ v 73 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 39 ∨ v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b50 : ¬ v 50 := u7x0 (d18542 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b58 : ¬ v 58 := u7x0 (d18543 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20750 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 201 ∨ v 237 ∨ ¬ v 84 ∨ ¬ v 73 ∨ v 238 ∨ v 202 ∨ v 20 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d20751 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 39 ∨ v 75 ∨ v 80 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  exact u5x5 h.g11.c1207 b8 b77 (neg2 b70) b14 b80

theorem d20752 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 37 ∨ ¬ v 73 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 39 ∨ v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b74 : v 74 := u13x0 (d20749 v h) (neg2 b84) (neg2 b37) (neg2 b73) (neg2 b29) (neg2 b26) (neg2 b39) b20 b80 b41 (neg2 b2) b6 b25
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b36 : v 36 := u10x0 (d20750 v h) b201 b237 (neg2 b84) (neg2 b73) b238 b202 b20 b41 b25
  have b70 : ¬ v 70 := u9x0 (d20751 v h) (neg2 b36) (neg2 b37) (neg2 b39) b75 b80 b76 b6 b77
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20753 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 34 ∨ v 75 ∨ v 80 ∨ ¬ v 17 ∨ v 78 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : ¬ v 116 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b74 : ¬ v 74 := u7x4 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b17) (neg2 b3)
  exact u5x5 h.g11.c1138 b6 (neg2 b69) b74 b75 b76

theorem d20754 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b116 : v 116 := u8x0 (d20753 v h) b34 b75 b80 (neg2 b17) b78 b6 b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b73 : v 73 := u5x1 h.g14.c1701 b27 b30 (neg2 b79) b76
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  exact u13x13 (d20752 v h) (neg2 b84) (neg2 b37) (neg2 b73) (neg2 b29) (neg2 b26) (neg2 b39) b20 b80 b41 (neg2 b17) (neg2 b2) b6 b25

theorem d20755 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 163 ∨ v 168 ∨ v 196 ∨ v 201 ∨ v 237 ∨ v 233 ∨ v 197 ∨ v 19 ∨ v 180 ∨ ¬ v 5 ∨ v 28 ∨ v 31 ∨ ¬ v 84 ∨ ¬ v 7 ∨ v 144 ∨ ¬ v 23 ∨ v 20 ∨ ¬ v 79 ∨ v 41 ∨ ¬ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b36 : v 36 := u10x0 (d20750 v h) b201 b237 (neg2 b84) (neg2 b73) b238 b202 b20 b41 b25
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b132 : ¬ v 132 := u5x1 h.g39.c5043 b20 b163 b199 b235
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b216 : ¬ v 216 := u3x1 h.g46.c6518 (neg2 b271) b31
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b240 : ¬ v 240 := u6x0 (d17029 v h) b28 (neg2 b79) b341 b342 b343
  have b55 : v 55 := u5x3 h.g43.c5998 b31 b132 b168 (neg2 b252)
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  exact u4x4 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49) (neg2 b55)

theorem d20756 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b116 : v 116 := u8x0 (d20753 v h) b34 b75 b80 (neg2 b17) b78 b6 b25
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b31 : ¬ v 31 := u3x2 (d20408 v h) (neg2 b26) (neg2 b23)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b29 : ¬ v 29 := u11x0 (d20754 v h) (neg2 b26) b20 b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b5 : v 5 := u4x3 (d7886 v h) b76 (neg2 b66) b13
  have b180 : ¬ v 180 := u4x1 (d17201 v h) b13 b178 b179
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b74 : v 74 := u5x2 h.g15.c1737 b27 b29 (neg2 b79) b76
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b73 : ¬ v 73 := u22x0 (d20755 v h) b163 b168 b196 b201 b237 b233 b197 b19 b180 (neg2 b5) b28 b31 (neg2 b84) (neg2 b7) b144 (neg2 b23) b20 (neg2 b79) b41 (neg2 b17) b25
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20757 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b26 : ¬ v 26 := u10x0 (d20756 v h) b20 b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b116 : v 116 := u8x0 (d20753 v h) b34 b75 b80 (neg2 b17) b78 b6 b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b158 : ¬ v 158 := u12x8 (d19022 v h) b154 (neg2 b10) b156 b80 b189 b78 (neg2 b2) b157 b153 b77 b101
  have b3 : ¬ v 3 := u8x6 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 b101 b25
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 (d8054 v h) (neg2 b261) b3

theorem d20758 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 26 ∨ v 157 ∨ ¬ v 7 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u10x7 (d19017 v h) b154 b156 (neg2 b7) b80 b78 (neg2 b2) b157 b77 b101
  have b3 : ¬ v 3 := u8x6 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 b101 b25
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 (d8054 v h) (neg2 b261) b3

theorem d20759 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b116 : v 116 := u8x0 (d20753 v h) b34 b75 b80 (neg2 b17) b78 b6 b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b26 : ¬ v 26 := u10x0 (d20756 v h) b20 b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b74 : v 74 := u10x0 (d20757 v h) b20 b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b101 : v 101 := u10x0 (d20758 v h) b26 b157 (neg2 b7) b80 b41 (neg2 b17) b78 (neg2 b2) b25
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20760 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 42 ∨ ¬ v 29 ∨ ¬ v 116 ∨ v 157 ∨ v 107 ∨ ¬ v 26 ∨ v 34 ∨ v 67 ∨ ¬ v 36 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 78 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b3 : ¬ v 3 := u7x4 (d19308 v h) b80 b41 b78 (neg2 b17) b25 (neg2 b70)
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d20761 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 80 ∨ ¬ v 17 ∨ v 78 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d18165 v h) b80 b78 b25 (neg2 b69) (neg2 b74) (neg2 b17) (neg2 b3)

theorem d20762 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u9x0 (d20759 v h) b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u7x4 (d19308 v h) b80 b41 b78 (neg2 b17) b25 (neg2 b70)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u7x2 (d19020 v h) b41 b68 b67 b157 b3 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b44 : v 44 := u5x0 h.g18.c2333 b77 b78 (neg2 b87) b80
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b29 : ¬ v 29 := u16x2 (d20760 v h) b106 b42 (neg2 b116) b157 b107 (neg2 b26) b34 b67 (neg2 b36) b80 b41 (neg2 b17) b78 b6 b25
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d20763 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b20 : v 20 := u9x0 (d20759 v h) b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b3 : ¬ v 3 := u7x4 (d19308 v h) b80 b41 b78 (neg2 b17) b25 (neg2 b70)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b156 : v 156 := u7x2 (d19020 v h) b41 b68 b67 b157 b3 b101
  have b26 : ¬ v 26 := u9x0 (d20762 v h) b80 b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  exact u3x3 h.g25.c3478 (neg2 b156) (neg2 b79) b26

theorem d20764 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b80 : v 80 := u8x0 (d20763 v h) b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b20 : ¬ v 20 := u8x2 (d20517 v h) (neg2 b26) b71 b79 b78 b41 b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b157 : v 157 := u10x6 (d19031 v h) b41 b156 b79 b67 b78 (neg2 b2) b3 b77 b101
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b19 : ¬ v 19 := u4x0 h.g4.c410 (neg2 b24) (neg2 b35) (neg2 b40)
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b44 : v 44 := u3x2 h.g23.c3189 (neg2 b112) (neg2 b88)
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b370 : v 370 := u8x2 (d19193 v h) (neg2 b199) b27 b132 b43 b28 (neg2 b80) b369
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  exact u2x2 h.g54.c7332 (neg2 b370) b184

theorem d20765 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b80 : v 80 := u8x0 (d20763 v h) b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b79 : v 79 := u9x0 (d20764 v h) (neg2 b26) b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b73 : v 73 := u5x1 h.g14.c1701 b27 b30 (neg2 b79) b76
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b248 : ¬ v 248 := u5x2 (d17300 v h) (neg2 b73) b22 b246 b247
  have b212 : ¬ v 212 := u5x2 (d17253 v h) (neg2 b73) b22 b211 b210
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b140 : ¬ v 140 := u5x2 (d17141 v h) (neg2 b73) b22 b139 b138
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20766 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 157 ∨ v 116 ∨ v 41 ∨ ¬ v 17 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b156 : v 156 := u10x1 (d19031 v h) b41 b79 b67 b78 (neg2 b2) b157 b3 b77 b101
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20767 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 163 ∨ v 160 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  exact u5x5 (d17169 v h) b85 (neg2 b163) b161 b162 b160

theorem d20768 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 9 ∨ v 246 ∨ v 247 ∨ ¬ v 11 ∨ v 37 ∨ v 30 ∨ v 158 ∨ ¬ v 101 ∨ ¬ v 82 ∨ ¬ v 3 ∨ v 26 ∨ ¬ v 17 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b248 : v 248 := u4x0 (d16985 v h) b317 b318 (neg2 b82)
  have b61 : v 61 := u5x4 h.g40.c5235 b10 b37 b158 b194
  have b93 : v 93 := u4x0 (d17297 v h) (neg2 b248) b246 b247
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  exact u3x3 h.g22.c3101 (neg2 b101) (neg2 b93) b58

theorem d20769 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u8x0 (d20763 v h) b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b26 : ¬ v 26 := u8x0 (d20765 v h) b41 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b79 : v 79 := u8x0 (d20766 v h) b157 b116 b41 (neg2 b17) b78 (neg2 b2) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b101 : v 101 := u8x5 (d20593 v h) b41 (neg2 b17) b26 (neg2 b79) b78 (neg2 b3) b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b27 : v 27 := u6x0 (d20767 v h) (neg2 b163) b160 (neg2 b79) (neg2 b80) b85
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b20 : v 20 := u16x0 (d20768 v h) (neg2 b9) b246 b247 (neg2 b11) b37 b30 b158 (neg2 b101) (neg2 b82) (neg2 b3) b26 (neg2 b17) (neg2 b2) b6 b25
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b248 : v 248 := u4x0 (d16985 v h) b317 b318 (neg2 b82)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b12 : v 12 := u5x0 (d17298 v h) (neg2 b69) (neg2 b248) b246 b247
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d20770 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 270 ∨ ¬ v 87 ∨ v 203 ∨ v 167 ∨ v 309 ∨ ¬ v 38 ∨ v 85 ∨ v 202 ∨ v 19 ∨ v 22 ∨ v 157 ∨ ¬ v 46 ∨ ¬ v 73 ∨ ¬ v 10 ∨ v 20 ∨ ¬ v 26 ∨ v 72 ∨ v 165 ∨ v 3 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b165 : ¬ v 165 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b74 : v 74 := u17x12 (d20660 v h) (neg2 b29) (neg2 b46) b71 b165 (neg2 b38) (neg2 b87) b20 b72 b153 b69 b167 (neg2 b26) b189 b85 (neg2 b2) b76
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d20771 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b41 : v 41 := u7x0 (d20769 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b46 : v 46 := u5x2 h.g17.c2192 b42 b69 b47 b72
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b29 : ¬ v 29 := u25x0 (d20770 v h) b270 (neg2 b87) b203 b167 b309 (neg2 b38) b85 b202 b19 b22 b157 (neg2 b46) (neg2 b73) (neg2 b10) b20 (neg2 b26) b72 b165 b3 b153 b189 (neg2 b2) b6 b25
  have b74 : v 74 := u5x2 h.g15.c1737 b27 b29 (neg2 b79) b76
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b240 : ¬ v 240 := u6x2 (d17285 v h) b20 (neg2 b73) b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17236 v h) b20 (neg2 b73) b203 b201 b202
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  exact u4x4 (d17376 v h) b25 b271 b272 b270

theorem d20772 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b41 : v 41 := u7x0 (d20769 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b20 : v 20 := u9x0 (d20771 v h) (neg2 b26) b80 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b154 : v 154 := u12x0 (d19022 v h) (neg2 b10) b156 b80 b189 b78 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  exact u4x4 (d17358 v h) b106 b107 (neg2 b85) b43

theorem d20773 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 156 ∨ ¬ v 84 ∨ v 106 ∨ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b154 : v 154 := u12x0 (d19022 v h) (neg2 b10) b156 b80 b189 b78 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  exact u4x4 (d17358 v h) b106 b107 (neg2 b85) b43

theorem d20774 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ ¬ v 85 ∨ ¬ v 47 ∨ ¬ v 13 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b43 : v 43 := u4x3 (d17358 v h) b106 b107 (neg2 b85)
  exact u4x4 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43) (neg2 b47)

theorem d20775 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u7x0 (d20769 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : ¬ v 3 := u7x3 (d19225 v h) b78 b80 (neg2 b70) (neg2 b41) b77 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u8x0 (d20772 v h) b80 (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b20 : v 20 := u14x0 (d20773 v h) b156 (neg2 b84) b106 b80 (neg2 b41) (neg2 b17) b153 b189 b78 (neg2 b2) b76 b6 b77
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u12x0 (d19022 v h) (neg2 b10) b156 b80 b189 b78 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b107 : v 107 := u5x0 (d20774 v h) (neg2 b85) (neg2 b47) (neg2 b13) b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b43 : ¬ v 43 := u4x2 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b46)
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b59 : ¬ v 59 := u8x4 (d17481 v h) b69 b72 b26 (neg2 b5) (neg2 b27) b71 (neg2 b79)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b199 : ¬ v 199 := u5x3 h.g37.c4768 b6 b35 b43 b59
  have b235 : ¬ v 235 := u5x2 (d17277 v h) (neg2 b85) b43 b233 b234
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d20776 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 26 ∨ v 266 ∨ v 124 ∨ v 71 ∨ v 79 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b33 : ¬ v 33 := u6x2 (d20720 v h) (neg2 b24) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b46 : v 46 := u5x2 h.g17.c2188 b42 b69 b71 b48
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b19 : ¬ v 19 := u4x0 h.g4.c410 (neg2 b24) (neg2 b35) (neg2 b40)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b43 : ¬ v 43 := u4x2 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b46)
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b184 : ¬ v 184 := u4x1 (d17209 v h) b15 b182 b183
  have b370 : v 370 := u8x2 (d19193 v h) (neg2 b199) b27 b132 b43 b28 (neg2 b80) b369
  exact u2x2 h.g54.c7332 (neg2 b370) b184

theorem d20777 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 266 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 71 ∨ v 79 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b34 : ¬ v 34 := u8x0 (d18971 v h) b189 b67 (neg2 b80) (neg2 b26) (neg2 b2) b153 b25
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b20 : v 20 := u14x0 (d20776 v h) (neg2 b26) b266 b124 b71 b79 (neg2 b80) (neg2 b41) (neg2 b17) b153 b189 b78 (neg2 b2) b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b154 : v 154 := u12x0 (d19025 v h) (neg2 b48) (neg2 b10) b156 b79 b189 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : ¬ v 199 := u6x3 (d17231 v h) (neg2 b85) b43 b196 b198 b197
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20778 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 30 ∨ v 370 ∨ v 266 ∨ v 124 ∨ v 71 ∨ v 79 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b33 : ¬ v 33 := u6x2 (d20720 v h) (neg2 b24) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b44 : v 44 := u5x0 h.g18.c2332 b77 b78 b79 b48
  have b46 : v 46 := u5x2 h.g17.c2188 b42 b69 b71 b48
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b28 : ¬ v 28 := u4x0 h.g6.c552 (neg2 b30) (neg2 b44) (neg2 b46)
  have b34 : ¬ v 34 := u3x0 (d20424 v h) (neg2 b24) (neg2 b40)
  have b19 : ¬ v 19 := u4x0 h.g4.c410 (neg2 b24) (neg2 b35) (neg2 b40)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b43 : ¬ v 43 := u4x2 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b46)
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b199 : ¬ v 199 := u8x0 (d19193 v h) b27 b370 b132 b43 b28 (neg2 b80) b369
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20779 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 85 ∨ v 197 ∨ v 125 ∨ v 162 ∨ v 19 ∨ ¬ v 48 ∨ v 81 ∨ ¬ v 15 ∨ v 266 ∨ v 160 ∨ v 124 ∨ v 196 ∨ v 106 ∨ ¬ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : ¬ v 199 := u6x3 (d17231 v h) (neg2 b85) b43 b196 b198 b197
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20780 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : v 80 := u7x0 (d20775 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b41 : v 41 := u7x0 (d20769 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b106 : ¬ v 106 := u2x0 h.g56.c7478 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b26 : ¬ v 26 := u15x0 (d20777 v h) b266 b160 b124 b196 b71 b79 (neg2 b80) (neg2 b41) (neg2 b17) b153 b189 b78 (neg2 b2) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b20 : v 20 := u15x0 (d20778 v h) (neg2 b30) b370 b266 b124 b71 b79 (neg2 b80) (neg2 b41) (neg2 b17) b153 b189 b78 (neg2 b2) b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b88 : ¬ v 88 := u5x4 h.g18.c2331 b44 b77 b78 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b154 : v 154 := u12x0 (d19025 v h) (neg2 b48) (neg2 b10) b156 b79 b189 (neg2 b2) b157 (neg2 b158) b153 b77 b101
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b27 : v 27 := u15x0 (d20779 v h) (neg2 b85) b197 b125 b162 b19 (neg2 b48) b81 (neg2 b15) b266 b160 b124 b196 b106 (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b37 : v 37 := u5x1 h.g15.c1837 b33 b38 (neg2 b83) b68
  have b8 : v 8 := u5x0 h.g11.c1193 b77 b78 b79 (neg2 b72)
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d20781 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 79 ∨ ¬ v 80 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b73 : v 73 := u5x1 h.g14.c1701 b27 b30 (neg2 b79) b76
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b248 : ¬ v 248 := u5x2 (d17300 v h) (neg2 b73) b22 b246 b247
  have b212 : ¬ v 212 := u5x2 (d17253 v h) (neg2 b73) b22 b211 b210
  have b140 : ¬ v 140 := u5x2 (d17141 v h) (neg2 b73) b22 b139 b138
  have b176 : ¬ v 176 := u5x2 (d17197 v h) (neg2 b73) b22 b175 b174
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d20782 (v : Nat → Prop) (h : Inputs v) : v 101 ∨ v 75 ∨ v 234 ∨ v 126 ∨ v 198 ∨ v 233 ∨ v 197 ∨ v 125 ∨ v 107 ∨ ¬ v 82 ∨ ¬ v 3 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : ¬ v 101 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b21 : ¬ v 21 := u5x4 (d20428 v h) (neg2 b34) (neg2 b2) b153 b189
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d20783 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ v 156 ∨ v 157 ∨ ¬ v 82 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 110 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b101 : v 101 := u18x0 (d20782 v h) b75 b234 b126 b198 b233 b197 b125 b107 (neg2 b82) (neg2 b3) (neg2 b41) (neg2 b17) b153 b189 (neg2 b2) b76 b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b235 : ¬ v 235 := u5x2 (d17274 v h) b6 (neg2 b69) b233 b234
  have b74 : v 74 := u5x2 h.g11.c1138 b6 (neg2 b69) b75 b76
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b19 : v 19 := u11x0 (d15836 v h) b235 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b34 : ¬ v 34 := u3x1 (d20380 v h) (neg2 b35) (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : ¬ v 158 := u6x4 (d16888 v h) (neg2 b82) b34 b157 b156 b154
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 (d12724 v h) (neg2 b267) (neg2 b261)

theorem d20784 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 29 ∨ ¬ v 82 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 153 ∨ v 189 ∨ v 110 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b26 : ¬ v 26 := u8x0 (d20781 v h) (neg2 b29) (neg2 b79) (neg2 b80) b153 b189 (neg2 b2) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b27 : v 27 := u17x0 (d20783 v h) b20 b156 b157 (neg2 b82) (neg2 b3) (neg2 b79) (neg2 b80) (neg2 b41) (neg2 b17) b153 b189 b110 (neg2 b2) b76 b6 b77
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b11 : v 11 := u4x3 (d7686 v h) b30 (neg2 b79) (neg2 b80)
  have b247 : ¬ v 247 := u3x0 h.g32.c4066 (neg2 b80) b30
  have b211 : ¬ v 211 := u3x0 h.g30.c3834 (neg2 b80) b30
  have b175 : ¬ v 175 := u3x0 h.g27.c3602 (neg2 b80) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b246 : ¬ v 246 := u3x0 h.g32.c4058 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b69 : v 69 := u5x1 h.g14.c1621 b26 b30 (neg2 b79) (neg2 b80)
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b118 : ¬ v 118 := u3x0 h.g23.c3228 (neg2 b69) b4
  have b70 : ¬ v 70 := u7x5 (d16747 v h) b4 (neg2 b69) b26 (neg2 b80) (neg2 b79) b118
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b248 : v 248 := u4x0 (d16985 v h) b317 b318 (neg2 b82)
  have b93 : v 93 := u4x0 (d17297 v h) (neg2 b248) b246 b247
  have b73 : ¬ v 73 := u5x0 (d17300 v h) b22 (neg2 b248) b246 b247
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  exact u8x8 (d17709 v h) (neg2 b57) (neg2 b43) b75 (neg2 b41) b76 b6 b73 (neg2 b3)

theorem d20785 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b41 : v 41 := u7x0 (d20769 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b80 : v 80 := u7x0 (d20775 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : v 79 := u7x0 (d20780 v h) (neg2 b17) b153 b189 (neg2 b2) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b26 : ¬ v 26 := u8x0 (d20781 v h) (neg2 b29) (neg2 b79) (neg2 b80) b153 b189 (neg2 b2) b76
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b20 : v 20 := u15x0 (d20784 v h) (neg2 b29) (neg2 b82) (neg2 b3) (neg2 b79) (neg2 b80) (neg2 b41) (neg2 b17) b153 b189 b110 (neg2 b2) b76 b6 b77
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b33 : ¬ v 33 := u6x1 (d20739 v h) (neg2 b20) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b70 : ¬ v 70 := u7x5 (d16747 v h) b4 (neg2 b69) b26 (neg2 b80) (neg2 b79) b118
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b158 : ¬ v 158 := u6x4 (d16888 v h) (neg2 b82) b34 b157 b156 b154
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b71 : ¬ v 71 := u5x4 (d12033 v h) b8 (neg2 b69) b112 b110
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b127 : ¬ v 127 := u5x1 h.g37.c4718 b6 b158 b194 b230
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b86 : ¬ v 86 := u6x1 (d16882 v h) b42 (neg2 b122) b121 b120 b118
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b45 : v 45 := u5x1 h.g17.c2223 b42 b70 b71 (neg2 b88)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b27 : v 27 := u6x0 (d20767 v h) (neg2 b163) b160 (neg2 b79) (neg2 b80) b85
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d20786 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 13 ∨ v 75 ∨ v 20 ∨ ¬ v 26 ∨ v 41 ∨ ¬ v 79 ∨ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b29 : ¬ v 29 := u6x1 (d18185 v h) (neg2 b26) b153 (neg2 b30) (neg2 b2) b189
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b240 : v 240 := u4x3 (d8038 v h) b204 b25 b41
  exact u6x6 (d17029 v h) (neg2 b240) b28 (neg2 b79) b341 b342 b343

theorem d20787 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 26 ∨ v 41 ∨ v 80 ∨ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b27 : v 27 := u14x0 (d20786 v h) b28 b13 b75 b20 (neg2 b26) b41 (neg2 b79) b17 b153 b189 (neg2 b2) b76 b25
  have b29 : ¬ v 29 := u6x4 (d20629 v h) (neg2 b26) b189 b153 (neg2 b27) (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d20788 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 41 ∨ v 80 ∨ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b20 : v 20 := u11x0 (d20787 v h) (neg2 b26) b41 b80 b17 b153 b189 b78 (neg2 b2) b76 b25
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b27 : ¬ v 27 := u7x0 (d18985 v h) b189 b67 (neg2 b26) (neg2 b2) b153 b25
  have b74 : v 74 := u5x2 h.g14.c1683 b27 b73 (neg2 b79) b76
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d20789 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 43 ∨ v 27 ∨ v 162 ∨ ¬ v 84 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 39 ∨ ¬ v 7 ∨ v 85 ∨ v 80 ∨ v 17 ∨ v 78 ∨ ¬ v 2 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b35 : ¬ v 35 := u4x0 h.g7.c633 (neg2 b39) (neg2 b43) (neg2 b47)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : ¬ v 199 := u6x3 (d17227 v h) b6 (neg2 b69) b196 b198 b197
  exact u2x2 h.g45.c6479 (neg2 b267) b199

theorem d20790 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 29 ∨ v 27 ∨ v 162 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 39 ∨ ¬ v 7 ∨ v 75 ∨ v 41 ∨ v 80 ∨ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : ¬ v 5 := u16x0 (d20789 v h) (neg2 b43) b27 b162 (neg2 b84) (neg2 b69) (neg2 b74) (neg2 b39) (neg2 b7) b85 b80 b17 b78 (neg2 b2) b6 b77
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b47 : ¬ v 47 := u4x3 h.g7.c633 (neg2 b35) (neg2 b39) (neg2 b43)
  have b9 : ¬ v 9 := u4x0 h.g0.c79 (neg2 b11) (neg2 b29) (neg2 b30)
  have b45 : v 45 := u5x1 h.g17.c2147 b41 b66 b47 b68
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d20791 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 161 ∨ v 162 ∨ v 157 ∨ v 156 ∨ v 85 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : ¬ v 86 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d20792 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 20 ∨ v 41 ∨ v 80 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u6x0 (d20785 v h) b153 b189 (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b26 : ¬ v 26 := u10x0 (d20788 v h) b41 b80 b17 b153 b189 b78 (neg2 b2) b76 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b86 : v 86 := u7x0 (d20791 v h) b161 b162 b157 b156 b85 b17
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b5 : ¬ v 5 := u16x0 (d20789 v h) (neg2 b43) b27 b162 (neg2 b84) (neg2 b69) (neg2 b74) (neg2 b39) (neg2 b7) b85 b80 b17 b78 (neg2 b2) b6 b77
  have b29 : ¬ v 29 := u19x1 (d20790 v h) (neg2 b43) b27 b162 b68 (neg2 b84) (neg2 b39) (neg2 b7) b75 b41 b80 b17 b153 b189 b78 (neg2 b2) b76 b6 b77
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  exact u5x5 h.g13.c1575 b25 b29 b66 (neg2 b79) b68

theorem d20793 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 310 ∨ v 30 ∨ ¬ v 29 ∨ ¬ v 27 ∨ v 162 ∨ v 157 ∨ v 68 ∨ ¬ v 106 ∨ ¬ v 23 ∨ v 20 ∨ v 156 ∨ v 26 ∨ v 41 ∨ v 17 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b87 : ¬ v 87 := u5x3 h.g17.c2153 b41 b45 (neg2 b86) b68
  have b47 : v 47 := u5x3 h.g17.c2156 b41 b45 (neg2 b86) b68
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b19 : ¬ v 19 := u4x0 h.g5.c437 (neg2 b23) (neg2 b43) (neg2 b47)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b272 : ¬ v 272 := u6x0 (d11165 v h) b309 b19 (neg2 b74) b310 b30
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  exact u3x3 h.g45.c6482 (neg2 b267) (neg2 b204) b20

theorem d20794 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 106 ∨ ¬ v 7 ∨ ¬ v 12 ∨ ¬ v 23 ∨ v 20 ∨ v 26 ∨ v 41 ∨ ¬ v 79 ∨ v 80 ∨ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b34 : ¬ v 34 := u5x1 (d20736 v h) (neg2 b23) b153 b189 (neg2 b2)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b158 : ¬ v 158 := u16x0 (d20793 v h) b310 b30 (neg2 b29) (neg2 b27) b162 b157 b68 (neg2 b106) (neg2 b23) b20 b156 b26 b41 b17 b25
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b240 : ¬ v 240 := u6x0 (d16974 v h) b20 b310 (neg2 b74) b311 b309
  have b49 : v 49 := u4x2 (d8044 v h) b240 b25 b41
  have b50 : v 50 := u5x3 h.g36.c4561 b26 (neg2 b122) b168 b240
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b55 : ¬ v 55 := u3x2 (d20391 v h) (neg2 b50) (neg2 b23)
  exact u5x5 h.g20.c2679 b52 b77 b54 b55 b80

theorem d20795 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 41 ∨ v 80 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b17 : ¬ v 17 := u6x0 (d20785 v h) b153 b189 (neg2 b2) b6 b25
  have b26 : ¬ v 26 := u10x0 (d20788 v h) b41 b80 b17 b153 b189 b78 (neg2 b2) b76 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b27 : v 27 := u9x0 (d20792 v h) b20 b41 b80 b153 b189 (neg2 b2) b6 b25
  have b29 : ¬ v 29 := u17x0 (d20794 v h) (neg2 b27) (neg2 b3) (neg2 b106) (neg2 b7) (neg2 b12) (neg2 b23) b20 b26 b41 (neg2 b79) b80 b17 b153 b189 (neg2 b2) b25
  have b66 : v 66 := u5x2 h.g13.c1575 b25 b29 (neg2 b79) b68
  have b72 : v 72 := u5x4 h.g14.c1656 b26 b29 b70 (neg2 b79)
  have b178 : ¬ v 178 := u3x0 h.g27.c3616 (neg2 b66) b13
  have b142 : ¬ v 142 := u3x0 h.g25.c3384 (neg2 b66) b13
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b250 : ¬ v 250 := u3x0 h.g32.c4080 (neg2 b66) b13
  have b214 : ¬ v 214 := u3x0 h.g30.c3848 (neg2 b66) b13
  have b14 : v 14 := u7x4 (d16840 v h) (neg2 b72) (neg2 b69) b250 b142 b178 b214
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b38 : ¬ v 38 := u4x2 h.g3.c278 (neg2 b12) (neg2 b14) (neg2 b39)
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d20796 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 23 ∨ v 21 ∨ v 115 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b68 : v 68 := u5x4 h.g12.c1343 b17 b21 (neg2 b74) b23
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d20797 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 115 ∨ v 80 ∨ v 17 ∨ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b74 : ¬ v 74 := u5x0 (d20796 v h) b23 b21 b115 b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b22 : v 22 := u5x2 h.g12.c1352 b17 b21 b23 b68
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d20798 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u6x0 (d20785 v h) b153 b189 (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b20 : ¬ v 20 := u9x0 (d20797 v h) b115 b80 b17 b153 b189 b78 (neg2 b2) b6
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b41 : v 41 := u8x1 (d20795 v h) b20 b80 b153 b189 (neg2 b2) b6 b25
  have b12 : v 12 := u5x2 h.g10.c1129 b6 b73 b75 b76
  have b70 : ¬ v 70 := u5x2 h.g10.c1120 b6 b73 b75 b76
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b43 : v 43 := u7x0 (d16839 v h) b75 b6 b76 (neg2 b69) (neg2 b41) b73
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b49 : ¬ v 49 := u8x0 (d17712 v h) (neg2 b43) (neg2 b12) b75 (neg2 b41) b76 b73 (neg2 b3)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b168 : v 168 := u4x1 (d8028 v h) b25 b49 b57
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d20799 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 116 ∨ v 17 ∨ v 153 ∨ v 189 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b21 : ¬ v 21 := u5x4 (d20428 v h) (neg2 b34) (neg2 b2) b153 b189
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d20800 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u6x0 (d20785 v h) b153 b189 (neg2 b2) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b80 : v 80 := u6x0 (d20798 v h) b153 b189 (neg2 b2) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d20801 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 80 ∨ ¬ v 3 ∨ v 78 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b41 : v 41 := u7x1 (d19308 v h) b80 b78 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  exact u7x7 (d19225 v h) b78 b80 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)

theorem d20802 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 41 ∨ v 17 ∨ v 151 ∨ v 115 ∨ ¬ v 153 ∨ v 76 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b151 : ¬ v 151 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b33 : ¬ v 33 := u7x3 (d17768 v h) b75 b41 b76 b6 b73 (neg2 b3)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : ¬ v 74 := u6x0 (d17569 v h) b151 b115 b33 (neg2 b153) b17
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d20803 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 4 ∨ ¬ v 27 ∨ v 101 ∨ v 41 ∨ ¬ v 158 ∨ v 80 ∨ ¬ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b152 : ¬ v 152 := u2x0 h.g25.c3449 b88
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b66 : ¬ v 66 := u4x0 (d17162 v h) (neg2 b153) b152 b151
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b26 : v 26 := u3x2 h.g25.c3478 (neg2 b156) (neg2 b79)
  exact u6x6 (d19106 v h) (neg2 b27) (neg2 b42) (neg2 b29) (neg2 b2) b189 (neg2 b26)

theorem d20804 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 2 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  exact u5x5 h.g16.c2011 b36 b77 b78 b39 b80

theorem d20805 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 41 ∨ v 80 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b153 : v 153 := u5x0 (d20800 v h) b189 (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b17 : ¬ v 17 := u6x0 (d20801 v h) b80 (neg2 b3) b78 b6 b25
  have b75 : v 75 := u8x0 (d20802 v h) b41 b17 b151 b115 (neg2 b153) b76 b6
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b34 : ¬ v 34 := u6x0 (d20804 v h) (neg2 b20) b80 b78 (neg2 b2) b77
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b4 : ¬ v 4 := u4x2 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b14)
  exact u12x12 (d20803 v h) (neg2 b116) b4 (neg2 b27) b101 b41 (neg2 b158) b80 (neg2 b153) b189 b78 (neg2 b2) b25

theorem d20806 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b153 : v 153 := u5x0 (d20800 v h) b189 (neg2 b2) b6 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b17 : ¬ v 17 := u6x0 (d20801 v h) b80 (neg2 b3) b78 b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b106 : v 106 := u7x0 (d20805 v h) b41 b80 b189 (neg2 b2) b6 b25
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b152 : v 152 := u5x3 (d17163 v h) (neg2 b74) b17 (neg2 b153) b151
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d20807 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 61 ∨ v 95 ∨ v 67 ∨ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b94 : ¬ v 94 := u5x2 h.g20.c2800 b57 b61 b67 b68
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d20808 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b153 : v 153 := u5x0 (d20800 v h) b189 (neg2 b2) b6 b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b17 : ¬ v 17 := u6x0 (d20801 v h) b80 (neg2 b3) b78 b6 b25
  have b266 : ¬ v 266 := u3x0 h.g45.c6472 (neg2 b153) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b41 : v 41 := u6x0 (d20806 v h) b80 b189 (neg2 b2) b6 b25
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b204 : v 204 := u4x1 (d8031 v h) b25 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b59 : v 59 := u4x0 (d13273 v h) (neg2 b153) b57 (neg2 b199)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b343 : ¬ v 343 := u2x0 h.g52.c7108 b216
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b29 : v 29 := u6x1 (d17031 v h) (neg2 b244) (neg2 b79) b341 b342 b343
  have b95 : ¬ v 95 := u4x1 (d17337 v h) b57 b356 b355
  have b27 : v 27 := u3x2 h.g45.c6515 (neg2 b271) (neg2 b199)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b116 : ¬ v 116 := u5x0 (d20807 v h) b61 b95 b67 b57
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b96 : ¬ v 96 := u5x4 h.g20.c2792 b57 b61 b66 b67
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d20809 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 3 ∨ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u7x6 (d19313 v h) b79 b41 b78 (neg2 b17) (neg2 b3) b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d20810 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 41 ∨ v 116 ∨ v 152 ∨ ¬ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d20811 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 116 ∨ v 152 ∨ ¬ v 153 ∨ v 78 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b152 : ¬ v 152 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u6x0 (d20810 v h) b41 b116 b152 (neg2 b153) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b17 : ¬ v 17 := u6x1 (d20809 v h) b79 b41 (neg2 b3) b78 b25
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  exact u4x4 (d17160 v h) b86 (neg2 b153) b152 b151

theorem d20812 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 78 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b70 : ¬ v 70 := u7x6 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) (neg2 b3) b77
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  exact u2x2 (d12733 v h) (neg2 b107) (neg2 b101)

theorem d20813 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 80 ∨ ¬ v 153 ∨ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b41 : v 41 := u6x0 (d20811 v h) b116 b152 (neg2 b153) b78 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b33 : v 33 := u6x4 (d17566 v h) (neg2 b80) b151 b115 b25 (neg2 b153)
  have b22 : ¬ v 22 := u6x0 (d20577 v h) (neg2 b33) b189 (neg2 b41) (neg2 b2) (neg2 b17)
  have b24 : ¬ v 24 := u6x0 (d20720 v h) (neg2 b17) (neg2 b33) b189 (neg2 b41) (neg2 b2)
  have b23 : ¬ v 23 := u6x0 (d20738 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  have b20 : ¬ v 20 := u6x0 (d20739 v h) (neg2 b33) (neg2 b17) b189 (neg2 b41) (neg2 b2)
  exact u5x5 h.g13.c1462 b20 b77 b22 b23 b24

theorem d20814 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 17 ∨ ¬ v 41 ∨ ¬ v 80 ∨ ¬ v 153 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b33 : v 33 := u6x4 (d17566 v h) (neg2 b80) b151 b115 b25 (neg2 b153)
  have b86 : v 86 := u4x0 (d17160 v h) (neg2 b153) b152 b151
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d20815 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b153 : v 153 := u5x0 (d20800 v h) b189 (neg2 b2) b6 b25
  have b80 : v 80 := u5x0 (d20808 v h) b189 (neg2 b2) b6 b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b41 : v 41 := u6x0 (d20811 v h) b116 b152 (neg2 b153) b78 b25
  have b17 : ¬ v 17 := u7x0 (d20813 v h) (neg2 b80) (neg2 b153) b189 b78 (neg2 b2) b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u6x0 (d20814 v h) b17 (neg2 b41) (neg2 b80) (neg2 b153) b25
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : v 115 := u4x1 (d17107 v h) b116 (neg2 b74) b17
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d20816 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 41 ∨ v 80 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u6x0 (d20761 v h) b80 (neg2 b17) b78 b6 b25
  have b3 : ¬ v 3 := u6x2 (d20801 v h) (neg2 b17) b80 b78 b6 b25
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b4 : v 4 := u4x1 (d11056 v h) (neg2 b189) b41 b3
  have b42 : v 42 := u5x1 (d18862 v h) b41 (neg2 b189) b3 b101
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b14 : ¬ v 14 := u7x4 (d15744 v h) (neg2 b2) (neg2 b44) (neg2 b4) (neg2 b42) b78 b80
  exact u5x5 h.g11.c1198 b8 b77 b78 b14 b80

theorem d20817 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b17 : ¬ v 17 := u6x0 (d20816 v h) b41 b80 (neg2 b2) b6 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  exact u3x3 h.g46.c6541 (neg2 b274) (neg2 b168) b7

theorem d20818 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 80 ∨ v 153 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u5x0 (d20817 v h) b80 (neg2 b2) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b3 : ¬ v 3 := u6x2 (d20801 v h) (neg2 b17) b80 b78 b6 b25
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b49 : ¬ v 49 := u8x2 (d20745 v h) (neg2 b17) b153 (neg2 b33) b80 (neg2 b41) (neg2 b2) b77
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d20819 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 95 ∨ ¬ v 29 ∨ v 67 ∨ v 328 ∨ v 57 ∨ ¬ v 27 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b61 : v 61 := u5x1 (d20807 v h) (neg2 b116) b95 b67 b57
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b59 : ¬ v 59 := u4x2 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b61)
  have b327 : v 327 := u4x2 (d17329 v h) b57 (neg2 b94) b328
  exact u3x3 h.g50.c6979 (neg2 b327) (neg2 b163) b59

theorem d20820 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 153 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b41 : v 41 := u5x0 (d20817 v h) b80 (neg2 b2) b6 b25
  have b17 : ¬ v 17 := u6x0 (d20818 v h) b80 b153 (neg2 b2) b6 b25
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b270 : v 270 := u4x1 (d17600 v h) b25 b272 (neg2 b189)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b34 : ¬ v 34 := u6x0 (d20804 v h) (neg2 b20) b80 b78 (neg2 b2) b77
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b29 : v 29 := u6x1 (d17031 v h) (neg2 b244) (neg2 b79) b341 b342 b343
  have b95 : ¬ v 95 := u4x1 (d17337 v h) b57 b356 b355
  have b116 : ¬ v 116 := u8x0 (d20819 v h) b95 (neg2 b29) b67 b328 b57 (neg2 b27) (neg2 b163)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  exact u3x3 (d20572 v h) (neg2 b101) b106 b6

theorem d20821 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 189 ∨ v 78 ∨ ¬ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u6x3 (d20809 v h) b79 (neg2 b17) b41 b78 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : v 42 := u9x3 (d12766 v h) (neg2 b230) b377 b349 b293 b376 b348 b292 b101
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b20 : ¬ v 20 := u3x2 (d20412 v h) (neg2 b44) (neg2 b42)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u8x8 (d20729 v h) b153 b20 (neg2 b17) (neg2 b33) (neg2 b49) b79 (neg2 b2) b77

theorem d20822 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b101 : v 101 := u6x5 (d19319 v h) (neg2 b189) (neg2 b79) b116 b188 b25
  have b33 : v 33 := u6x3 (d17594 v h) b25 b188 b116 (neg2 b189) (neg2 b79)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b49 : v 49 := u4x3 (d17109 v h) b116 b115 (neg2 b90)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  exact u4x4 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49) (neg2 b51)

theorem d20823 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 70 ∨ ¬ v 75 ∨ ¬ v 80 ∨ ¬ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b33 : v 33 := u6x4 (d17590 v h) (neg2 b80) b187 b115 b25 (neg2 b189)
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  exact u8x8 (d17605 v h) b76 (neg2 b33) b74 b6 (neg2 b189) (neg2 b70) b73 (neg2 b3)

theorem d20824 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u5x0 (d20820 v h) b153 (neg2 b2) b6 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : ¬ v 79 := u5x0 (d20822 v h) (neg2 b80) (neg2 b189) b6 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u7x0 (d20823 v h) (neg2 b70) (neg2 b75) (neg2 b80) (neg2 b189) b6 b25
  have b3 : ¬ v 3 := u6x4 (d20589 v h) (neg2 b17) b79 b78 (neg2 b70) b25
  have b41 : v 41 := u9x2 (d20821 v h) b79 (neg2 b17) (neg2 b80) b153 (neg2 b189) b78 (neg2 b2) b25
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b49 : ¬ v 49 := u8x3 (d20731 v h) (neg2 b17) b153 (neg2 b33) b79 (neg2 b41) (neg2 b2) b77
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d20825 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u4x0 (d20748 v h) (neg2 b2) b6 b25
  have b189 : v 189 := u4x0 (d20815 v h) (neg2 b2) b6 b25
  have b153 : v 153 := u4x0 (d20824 v h) (neg2 b2) b6 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b270 : ¬ v 270 := u3x0 h.g45.c6505 (neg2 b153) b25
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b17 : v 17 := u3x2 h.g45.c6480 (neg2 b267) (neg2 b189)
  have b80 : v 80 := u6x1 (d20801 v h) (neg2 b17) (neg2 b3) b78 b6 b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : ¬ v 79 := u5x0 (d20822 v h) (neg2 b80) (neg2 b189) b6 b25
  have b41 : v 41 := u6x0 (d20811 v h) b116 b152 (neg2 b153) b78 b25
  exact u6x6 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78 b77

theorem d20826 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b115 : ¬ v 115 := u7x0 (d20611 v h) b3 b41 b2 (neg2 b17) (neg2 b26) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u11x11 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b157 b3 b25 b101

theorem d20827 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b3 : v 3 := u8x0 (d20826 v h) (neg2 b78) (neg2 b17) b41 b80 (neg2 b34) b2 b25
  have b79 : v 79 := u6x1 (d20574 v h) b80 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  exact u10x10 (d20586 v h) b41 b2 (neg2 b116) (neg2 b29) (neg2 b79) (neg2 b17) (neg2 b26) b101 (neg2 b3) b25

theorem d20828 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b78 : ¬ v 78 := u7x0 (d20827 v h) (neg2 b17) b41 b80 (neg2 b34) b2 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u6x2 (d20801 v h) (neg2 b17) b80 b78 b6 b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u11x3 (d18961 v h) (neg2 b34) b188 b33 b80 b68 b2 b157 b3 b25 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  exact u9x9 (d19403 v h) b157 (neg2 b4) b156 b33 (neg2 b34) b2 b41 b3 b101

theorem d20829 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 17 ∨ v 41 ∨ v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b79 : ¬ v 79 := u5x3 h.g14.c1584 b25 b29 (neg2 b78) b68
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b156 : v 156 := u8x0 (d18945 v h) b80 b79 b154 b157 (neg2 b158) b77 b101
  exact u3x3 h.g25.c3475 (neg2 b156) (neg2 b67) b2

theorem d20830 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 4 ∨ v 17 ∨ v 41 ∨ v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b78 : ¬ v 78 := u6x0 (d20829 v h) b17 b41 b80 b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b29 : v 29 := u6x1 (d7588 v h) b25 b80 b68 b78 b66
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b26 : ¬ v 26 := u3x0 (d20403 v h) (neg2 b29) (neg2 b21)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  exact u3x3 h.g25.c3478 (neg2 b156) (neg2 b79) b26

theorem d20831 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 153 ∨ ¬ v 27 ∨ ¬ v 34 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : ¬ v 5 := u7x4 (d18887 v h) (neg2 b27) (neg2 b34) (neg2 b26) b189 b153 b25
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d20832 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ v 4 ∨ ¬ v 79 ∨ ¬ v 20 ∨ v 17 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : ¬ v 26 := u6x0 (d20831 v h) b153 (neg2 b27) (neg2 b34) b189 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d20833 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u6x0 (d20828 v h) b41 b80 (neg2 b34) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b78 : ¬ v 78 := u6x0 (d20829 v h) b17 b41 b80 b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b116 : ¬ v 116 := u7x0 (d20830 v h) b4 b17 b41 b80 b6 b25
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b33 : ¬ v 33 := u4x2 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b39)
  have b153 : v 153 := u8x0 (d20832 v h) b4 (neg2 b79) (neg2 b20) b17 b189 b6 b25
  have b152 : v 152 := u6x3 (d20810 v h) (neg2 b79) b41 b116 (neg2 b153) b25
  have b57 : v 57 := u10x1 (d17586 v h) b76 b33 (neg2 b27) b74 b6 (neg2 b153) (neg2 b70) b17 (neg2 b3)
  have b68 : ¬ v 68 := u2x0 (d16341 v h) (neg2 b152)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b59 : v 59 := u7x1 (d16650 v h) b76 b6 b74 (neg2 b57) b73 (neg2 b3)
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b60 : v 60 := u5x0 h.g21.c2986 b77 b78 b63 b80
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b7 : v 7 := u3x2 h.g22.c3177 (neg2 b111) (neg2 b67)
  exact u4x4 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59) (neg2 b60)

theorem d20834 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 88 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 8 ∨ v 79 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 66 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b38 : ¬ v 38 := u3x0 (d20399 v h) (neg2 b22) (neg2 b34)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b10 : v 10 := u5x1 h.g11.c1168 b6 b74 (neg2 b71) b76
  have b39 : ¬ v 39 := u4x1 h.g7.c637 (neg2 b36) (neg2 b44) (neg2 b47)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g15.c1823 b33 b37 b66 b39 (neg2 b84)

theorem d20835 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 79 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b67 : v 67 := u7x1 (d20585 v h) (neg2 b34) b66 b68 (neg2 b17) (neg2 b26) b25
  have b157 : v 157 := u11x7 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b3 b25 b101
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b20 : v 20 := u14x0 (d20834 v h) (neg2 b88) b72 (neg2 b84) (neg2 b8) b79 (neg2 b17) (neg2 b41) b80 (neg2 b34) b66 b76 b6 b77
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  exact u15x15 (d20614 v h) (neg2 b116) (neg2 b5) (neg2 b34) b4 (neg2 b46) b33 b80 b42 b3 b2 (neg2 b17) (neg2 b26) b101 b6 b25

theorem d20836 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 78 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u6x0 (d20710 v h) (neg2 b17) b79 b80 (neg2 b41) b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b116 : ¬ v 116 := u9x0 (d20835 v h) b79 (neg2 b26) (neg2 b17) (neg2 b41) b80 (neg2 b34) b6 b25
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u7x3 (d20585 v h) (neg2 b34) b67 b66 (neg2 b17) (neg2 b26) b25
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u5x2 (d14363 v h) b3 b2 (neg2 b68) (neg2 b11)
  have b5 : v 5 := u6x0 (d20533 v h) (neg2 b68) (neg2 b17) (neg2 b115) b3 b6
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u12x0 (d18946 v h) (neg2 b11) (neg2 b34) (neg2 b8) b80 b33 (neg2 b5) (neg2 b26) (neg2 b115) b66 b3 b25
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d20837 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 72 ∨ v 3 ∨ v 69 ∨ v 27 ∨ v 153 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 80 ∨ v 189 ∨ v 2 ∨ v 76 ∨ v 6 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b74 : ¬ v 74 := u5x2 h.g13.c1451 b20 b77 b23 b80
  have b22 : v 22 := u5x2 h.g13.c1460 b20 b77 b23 b80
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  have b10 : ¬ v 10 := u14x11 (d19458 v h) b37 (neg2 b43) b193 b229 b68 b72 (neg2 b5) b33 b189 b4 b2 b153 (neg2 b70)
  exact u5x5 h.g11.c1168 b6 b10 b74 (neg2 b71) b76

theorem d20838 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 11 ∨ ¬ v 67 ∨ v 42 ∨ v 2 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  exact u11x11 (d18428 v h) (neg2 b67) b12 b229 b193 (neg2 b43) b2 b190 b226 (neg2 b5) b4 (neg2 b70)

theorem d20839 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 78 ∨ ¬ v 17 ∨ v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b41 : v 41 := u5x0 (d20833 v h) b80 b189 b6 b25
  have b79 : v 79 := u8x0 (d20836 v h) (neg2 b78) (neg2 b17) (neg2 b41) b80 (neg2 b34) b6 b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b27 : ¬ v 27 := u9x4 (d17555 v h) (neg2 b78) b68 b101 b25 (neg2 b5) b153 b189 (neg2 b79)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b20 : v 20 := u17x0 (d20837 v h) b72 b3 b69 b27 b153 b68 (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b41) b80 b189 b2 b76 b6 b77
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b7 : v 7 := u4x0 (d19563 v h) b36 b44 b189
  have b8 : ¬ v 8 := u8x0 (d20838 v h) (neg2 b7) (neg2 b20) (neg2 b11) (neg2 b67) b42 b2 b6
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b46 : v 46 := u5x2 h.g17.c2187 b42 b69 b71 (neg2 b88)
  exact u15x15 (d20614 v h) (neg2 b116) (neg2 b5) (neg2 b34) b4 (neg2 b46) b33 b80 b42 b3 b2 (neg2 b17) (neg2 b26) b101 b6 b25

theorem d20840 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b41 : v 41 := u5x0 (d20833 v h) b80 b189 b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b79 : v 79 := u8x0 (d20836 v h) (neg2 b78) (neg2 b17) (neg2 b41) b80 (neg2 b34) b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b27 : ¬ v 27 := u9x4 (d17555 v h) (neg2 b78) b68 b101 b25 (neg2 b5) b153 b189 (neg2 b79)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b3 : v 3 := u7x0 (d20839 v h) (neg2 b78) (neg2 b17) b80 b189 b6 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  have b10 : ¬ v 10 := u14x11 (d19458 v h) b37 (neg2 b43) b193 b229 b68 b72 (neg2 b5) b33 b189 b4 b2 b153 (neg2 b70)
  exact u5x5 h.g11.c1177 b6 b10 (neg2 b70) (neg2 b71) b76

theorem d20841 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 17 ∨ v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b78 : ¬ v 78 := u6x0 (d20840 v h) (neg2 b17) b80 b189 b6 b25
  have b3 : ¬ v 3 := u6x2 (d20801 v h) (neg2 b17) b80 b78 b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b41 : v 41 := u5x0 (d20833 v h) b80 b189 b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b67 : v 67 := u7x1 (d20585 v h) (neg2 b34) b66 b68 (neg2 b17) (neg2 b26) b25
  have b157 : v 157 := u11x7 (d18961 v h) (neg2 b34) b188 b33 (neg2 b26) b80 b68 b2 b3 b25 b101
  have b20 : v 20 := u17x0 (d20837 v h) b72 b3 b69 b27 b153 b68 (neg2 b29) (neg2 b26) (neg2 b17) (neg2 b41) b80 b189 b2 b76 b6 b77
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b8 : ¬ v 8 := u8x0 (d20838 v h) (neg2 b7) (neg2 b20) (neg2 b11) (neg2 b67) b42 b2 b6
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b43 : ¬ v 43 := u7x4 (d15736 v h) b71 b2 (neg2 b5) b42 b72 b69
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  exact u12x12 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118

theorem d20842 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u5x0 (d20833 v h) b80 b189 b6 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b78 : ¬ v 78 := u6x0 (d20840 v h) (neg2 b17) b80 b189 b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b3 : ¬ v 3 := u6x2 (d20801 v h) (neg2 b17) b80 b78 b6 b25
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u6x0 (d20841 v h) (neg2 b17) b80 b189 b6 b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b37 : v 37 := u9x0 (d18821 v h) (neg2 b30) b72 (neg2 b84) (neg2 b29) b2 b189 b33 b153
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b43 : v 43 := u9x4 (d18677 v h) b26 b2 b6 b27 b266 (neg2 b158) b25 b101
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b8 : v 8 := u5x0 h.g11.c1204 b77 (neg2 b70) (neg2 b71) b80
  have b4 : v 4 := u16x3 (d18822 v h) (neg2 b10) (neg2 b8) (neg2 b157) (neg2 b37) (neg2 b30) b72 b80 (neg2 b29) (neg2 b5) b78 b2 b189 (neg2 b43) b3 b77
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d20843 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 17 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 34 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b79 : ¬ v 79 := u5x3 h.g14.c1584 b25 b29 (neg2 b78) b68
  have b31 : v 31 := u5x3 h.g14.c1587 b25 b29 (neg2 b78) b68
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b5 : v 5 := u3x0 (d13988 v h) b106 (neg2 b67)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3243 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b33 : v 33 := u5x0 h.g15.c1823 b37 b66 b39 (neg2 b84)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b69 : v 69 := u7x6 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u7x7 (d17953 v h) b80 b46 b77 (neg2 b70) (neg2 b41) b79 (neg2 b3)

theorem d20844 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b41 : v 41 := u5x0 (d20833 v h) b80 b189 b6 b25
  have b17 : ¬ v 17 := u5x0 (d20842 v h) b80 b189 b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b78 : ¬ v 78 := u7x0 (d20843 v h) b17 (neg2 b41) b80 (neg2 b34) b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b153 : v 153 := u8x0 (d20832 v h) b4 (neg2 b79) (neg2 b20) b17 b189 b6 b25
  have b3 : v 3 := u2x0 (d12924 v h) (neg2 b153)
  have b33 : ¬ v 33 := u4x2 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b39)
  have b57 : ¬ v 57 := u6x1 (d17648 v h) (neg2 b41) (neg2 b3) b80 b77 b78
  have b74 : ¬ v 74 := u5x1 (d17574 v h) (neg2 b75) b33 (neg2 b153) b17
  exact u10x10 (d17586 v h) b76 b57 b33 (neg2 b27) b74 b6 (neg2 b153) (neg2 b70) b17 (neg2 b3)

theorem d20845 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 80 ∨ ¬ v 34 ∨ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b3 : v 3 := u7x1 (d20611 v h) (neg2 b115) b41 b2 (neg2 b17) (neg2 b26) b25
  have b156 : v 156 := u10x2 (d19190 v h) (neg2 b115) b33 b41 (neg2 b29) (neg2 b34) b2 (neg2 b26) (neg2 b3) b101
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d20846 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 80 ∨ ¬ v 34 ∨ v 2 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b26 : ¬ v 26 := u7x5 (d20611 v h) (neg2 b115) b3 b41 b2 (neg2 b17) b25
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b4 : ¬ v 4 := u9x1 (d19403 v h) b157 b156 b33 (neg2 b34) b2 b41 b3 b101
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d20847 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b78 : ¬ v 78 := u7x0 (d20845 v h) (neg2 b17) b41 (neg2 b80) (neg2 b34) b2 b25
  have b153 : ¬ v 153 := u6x3 (d20811 v h) b41 b116 b152 b78 b25
  have b3 : v 3 := u7x0 (d20846 v h) (neg2 b17) b41 (neg2 b80) (neg2 b34) b2 b25
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : v 79 := u6x1 (d20589 v h) (neg2 b17) b78 (neg2 b70) (neg2 b3) b25
  have b26 : v 26 := u7x5 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b154
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b19 : v 19 := u6x0 (d17229 v h) (neg2 b73) b196 (neg2 b199) b198 b197
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u4x3 (d17354 v h) b106 b107 (neg2 b89)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d20848 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 81 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b17 : ¬ v 17 := u5x0 (d20847 v h) b41 b189 b6 b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b153 : ¬ v 153 := u6x3 (d20811 v h) b41 b116 b152 b78 b25
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1939 b73 (neg2 b82) b39 b76
  have b19 : ¬ v 19 := u3x2 (d20380 v h) (neg2 b35) (neg2 b34)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b63 : v 63 := u5x4 h.g43.c5918 b23 b127 b163 b55
  have b235 : v 235 := u5x4 h.g43.c5970 b23 b39 b163 b55
  have b57 : ¬ v 57 := u4x2 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b63)
  have b93 : v 93 := u4x0 (d17273 v h) (neg2 b235) b233 b234
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d20849 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 270 ∨ v 370 ∨ v 79 ∨ v 74 ∨ ¬ v 199 ∨ ¬ v 14 ∨ v 73 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b256 : v 256 := u5x0 (d17076 v h) b371 b369 (neg2 b80) b370
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b32 : v 32 := u3x2 h.g46.c6527 (neg2 b272) (neg2 b256)
  have b28 : v 28 := u6x1 (d17079 v h) (neg2 b240) b371 b369 (neg2 b80) b370
  have b16 : ¬ v 16 := u4x1 h.g3.c252 (neg2 b14) (neg2 b31) (neg2 b32)
  have b8 : ¬ v 8 := u4x0 h.g3.c245 (neg2 b14) (neg2 b28) (neg2 b31)
  exact u5x5 h.g11.c1203 b8 b77 (neg2 b70) b79 b16

theorem d20850 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 338 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 79 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 267 ∨ v 337 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b19 : ¬ v 19 := u4x0 h.g5.c438 (neg2 b24) (neg2 b43) (neg2 b48)
  have b240 : v 240 := u4x3 (d8038 v h) b204 b25 b41
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  exact u6x6 (d17024 v h) (neg2 b240) b20 b337 b338 b339 (neg2 b75)

theorem d20851 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 79 ∨ v 41 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b17 : ¬ v 17 := u5x0 (d20847 v h) b41 b189 b6 b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b78 : ¬ v 78 := u4x3 (d17111 v h) b116 b115 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b153 : ¬ v 153 := u6x3 (d20811 v h) b41 b116 b152 b78 b25
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b26 : ¬ v 26 := u6x0 (d20848 v h) b81 b41 b189 b6 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b67 : ¬ v 67 := u5x0 (d19061 v h) b116 b2 b41 b157
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b43 : v 43 := u5x3 (d18740 v h) (neg2 b156) b110 b26 b77
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b27 : v 27 := u11x0 (d20849 v h) b270 b370 b79 b74 (neg2 b199) (neg2 b14) b73 (neg2 b80) (neg2 b70) b25
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b88 : ¬ v 88 := u5x4 h.g17.c2142 b41 b45 b66 b67
  have b48 : v 48 := u5x4 h.g17.c2143 b41 b45 b66 b67
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b20 : v 20 := u11x0 (d20850 v h) b338 (neg2 b48) (neg2 b43) b79 b78 (neg2 b75) (neg2 b267) b337 b41 b25
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b24 : ¬ v 24 := u3x1 (d20424 v h) (neg2 b34) (neg2 b40)
  have b21 : v 21 := u5x1 h.g12.c1348 b17 b22 b67 b24
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d20852 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 74 ∨ ¬ v 3 ∨ v 73 ∨ v 41 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b57 : ¬ v 57 := u6x1 (d14817 v h) b76 b73 (neg2 b3) b74 (neg2 b33)
  have b35 : v 35 := u7x2 (d14814 v h) b76 b6 (neg2 b3) b74 (neg2 b33) b73
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d20853 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b17 : ¬ v 17 := u5x0 (d20847 v h) b41 b189 b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b33 : ¬ v 33 := u7x0 (d20852 v h) b74 (neg2 b3) b73 b41 b6 b25
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : v 79 := u6x1 (d20851 v h) b33 b41 b189 b6 b25
  have b26 : ¬ v 26 := u6x0 (d20848 v h) b81 b41 b189 b6 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  exact u5x5 (d16887 v h) b86 b157 b156 (neg2 b158) b154

theorem d20854 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 9 ∨ ¬ v 68 ∨ ¬ v 115 ∨ v 42 ∨ ¬ v 17 ∨ v 2 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b5 : v 5 := u6x0 (d20533 v h) (neg2 b68) (neg2 b17) (neg2 b115) b3 b6
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b4 : ¬ v 4 := u4x2 (d19693 v h) (neg2 b68) b71 b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b72 : v 72 := u7x5 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b69
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20855 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 17 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b41 : v 41 := u4x0 (d20853 v h) b189 b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b152 : ¬ v 152 := u3x0 h.g25.c3453 (neg2 b80) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b29 : v 29 := u4x2 (d19179 v h) (neg2 b78) (neg2 b80) b25
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b84 : ¬ v 84 := u5x4 h.g15.c1820 b33 b37 b66 (neg2 b83)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b153 : ¬ v 153 := u5x2 (d17164 v h) b25 (neg2 b78) b152 b151
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b3 : v 3 := u8x0 (d20854 v h) (neg2 b9) (neg2 b68) (neg2 b115) b42 (neg2 b17) b2 b6
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b10 : v 10 := u5x0 h.g40.c5251 b37 b45 b194 b230
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d20856 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 3 ∨ ¬ v 17 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b78 : ¬ v 78 := u5x0 (d20855 v h) (neg2 b17) b189 b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : v 41 := u4x0 (d20853 v h) b189 b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b68 : v 68 := u7x3 (d20585 v h) (neg2 b34) b67 b66 (neg2 b17) (neg2 b26) b25
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  exact u8x8 (d20854 v h) b3 (neg2 b9) (neg2 b68) (neg2 b115) b42 (neg2 b17) b2 b6

theorem d20857 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 17 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d20855 v h) (neg2 b17) b189 b6 b25
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b41 : v 41 := u4x0 (d20853 v h) b189 b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b3 : ¬ v 3 := u6x3 (d20812 v h) b79 (neg2 b17) (neg2 b41) b78 b77
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u3x2 (d20380 v h) (neg2 b35) (neg2 b34)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b26 : ¬ v 26 := u6x0 (d20856 v h) b3 (neg2 b17) b189 b6 b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  have b27 : ¬ v 27 := u5x1 (d19322 v h) (neg2 b30) b189 b153 (neg2 b29)
  have b43 : v 43 := u5x3 (d18740 v h) (neg2 b156) b110 b26 b77
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b5 : v 5 := u10x0 (d16293 v h) b19 b126 b162 b234 b198 b160 b196 b124 b106
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b72 : v 72 := u7x5 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b69
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b8 : v 8 := u5x0 h.g11.c1193 b77 b78 b79 (neg2 b72)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b240 : ¬ v 240 := u6x0 (d17079 v h) b28 b371 b369 (neg2 b80) b370
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d20858 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u4x0 (d20853 v h) b189 b6 b25
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u4x0 (d19495 v h) b2 (neg2 b158) b189
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : v 79 := u5x0 (d20857 v h) (neg2 b17) b189 b6 b25
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b151 : ¬ v 151 := u3x0 h.g25.c3445 (neg2 b79) b25
  have b29 : v 29 := u5x1 h.g13.c1576 b25 b66 (neg2 b79) (neg2 b80)
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b153 : ¬ v 153 := u6x5 (d17566 v h) (neg2 b80) b151 b115 b25 b33
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : v 26 := u7x5 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b154
  have b27 : ¬ v 27 := u6x2 (d20831 v h) (neg2 b26) b153 (neg2 b34) b189 b25
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b19 : v 19 := u6x0 (d17229 v h) (neg2 b73) b196 (neg2 b199) b198 b197
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b35 : ¬ v 35 := u3x0 (d20380 v h) (neg2 b34) (neg2 b19)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  exact u5x5 h.g37.c4766 b6 b35 b43 (neg2 b199) b230

theorem d20859 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b76 : ¬ v 76 := u3x0 (d20658 v h) b6 b25
  have b80 : v 80 := u4x0 (d20844 v h) b189 b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b41 : v 41 := u4x0 (d20853 v h) b189 b6 b25
  have b17 : ¬ v 17 := u4x0 (d20858 v h) b189 b6 b25
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b75 : v 75 := u5x3 h.g10.c1120 b6 b73 (neg2 b70) b76
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b57 : ¬ v 57 := u7x4 (d16729 v h) (neg2 b41) b74 (neg2 b14) b76 b73 (neg2 b3)
  have b43 : v 43 := u7x2 (d18087 v h) b76 b74 (neg2 b41) b6 b73 (neg2 b3)
  have b49 : v 49 := u4x0 (d8001 v h) b57 b163 b17
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2580 b51 b73 b74 b55 b76

theorem d20860 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b3 : v 3 := u4x3 (d20497 v h) (neg2 b189) b2 b41
  have b57 : v 57 := u4x1 (d8043 v h) b25 b41 (neg2 b189)
  have b240 : v 240 := u4x0 (d8041 v h) b25 b41 (neg2 b189)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b79 : v 79 := u7x3 (d20687 v h) b80 b101 (neg2 b17) (neg2 b189) b41 b25
  have b34 : ¬ v 34 := u6x3 (d20828 v h) (neg2 b17) b41 b80 b6 b25
  have b78 : v 78 := u7x2 (d19308 v h) b80 b41 (neg2 b17) (neg2 b3) b25 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  exact u15x15 (d19258 v h) b34 b2 b187 b115 (neg2 b79) (neg2 b57) (neg2 b240) b41 (neg2 b29) b343 (neg2 b189) (neg2 b26) (neg2 b3) b341 b101

theorem d20861 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u4x3 (d20497 v h) (neg2 b189) b2 b41
  have b80 : v 80 := u4x0 (d20860 v h) b41 b6 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : ¬ v 79 := u5x0 (d20822 v h) (neg2 b80) (neg2 b189) b6 b25
  have b78 : v 78 := u6x2 (d20589 v h) (neg2 b17) b79 (neg2 b70) (neg2 b3) b25
  have b34 : ¬ v 34 := u7x4 (d20845 v h) (neg2 b78) (neg2 b17) b41 (neg2 b80) b2 b25
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b115 : v 115 := u4x1 (d17111 v h) b116 b25 (neg2 b78)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d20862 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 116 ∨ v 3 ∨ v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b41 : v 41 := u3x0 (d20861 v h) b6 b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : ¬ v 34 := u8x5 (d20836 v h) b79 (neg2 b78) (neg2 b17) (neg2 b41) b80 b6 b25
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d20863 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 3 ∨ v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b79 : v 79 := u6x0 (d20862 v h) (neg2 b116) b3 b80 b6 b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b33 : v 33 := u5x2 (d18765 v h) (neg2 b79) (neg2 b189) b3 b25
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20864 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b41 : v 41 := u3x0 (d20861 v h) b6 b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u5x0 (d20863 v h) b3 b80 b6 b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : ¬ v 33 := u6x3 (d15645 v h) (neg2 b41) b80 (neg2 b17) b79 b77
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : ¬ v 34 := u8x5 (d20836 v h) b79 (neg2 b78) (neg2 b17) (neg2 b41) b80 b6 b25
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d20865 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b41 : v 41 := u3x0 (d20861 v h) b6 b25
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : v 3 := u4x0 (d20864 v h) b80 b6 b25
  have b79 : v 79 := u6x1 (d20574 v h) b80 (neg2 b17) (neg2 b70) (neg2 b3) b25
  have b78 : v 78 := u7x0 (d19225 v h) b80 (neg2 b70) (neg2 b3) (neg2 b41) b77 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b188 : v 188 := u5x2 (d17223 v h) b25 (neg2 b78) b187 (neg2 b189)
  have b116 : v 116 := u4x0 (d17111 v h) b115 b25 (neg2 b78)
  have b92 : v 92 := u2x1 h.g28.c3681 (neg2 b188)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  exact u4x4 (d19502 v h) b50 b34 b2 b42

theorem d20866 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr z))
  have b80 : v 80 := u3x0 (d20865 v h) b6 b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b33 : v 33 := u5x2 (d18764 v h) (neg2 b80) (neg2 b189) b3 b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u3x3 (d20383 v h) (neg2 b49) (neg2 b17) (neg2 b50)

theorem d20867 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr z)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u3x0 (d20825 v h) b6 b25
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u3x0 (d20859 v h) b6 b25
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b41 : v 41 := u3x0 (d20861 v h) b6 b25
  have b80 : v 80 := u3x0 (d20865 v h) b6 b25
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b79 : ¬ v 79 := u5x0 (d20822 v h) (neg2 b80) (neg2 b189) b6 b25
  have b3 : v 3 := u3x0 (d20866 v h) b6 b25
  have b115 : v 115 := u9x0 (d19278 v h) b116 b188 (neg2 b41) (neg2 b189) (neg2 b17) (neg2 b3) b25 b101
  have b78 : v 78 := u6x4 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b77
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b33 : v 33 := u3x2 h.g28.c3678 (neg2 b187) (neg2 b83)
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  have b34 : ¬ v 34 := u3x1 (d20385 v h) (neg2 b17) (neg2 b33)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  exact u4x4 (d19498 v h) b34 b50 (neg2 b158) b2

theorem d20868 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 116 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b115 : ¬ v 115 := u9x2 (d20664 v h) b80 b3 b101 (neg2 b17) b79 b41 (neg2 b2) b77
  have b20 : ¬ v 20 := u9x6 (d20599 v h) (neg2 b116) b3 b189 b41 (neg2 b2) b101 b79 b25
  have b74 : ¬ v 74 := u8x2 (d20667 v h) (neg2 b116) b3 b79 b189 b41 (neg2 b2) b25
  have b156 : v 156 := u9x1 (d19365 v h) b157 (neg2 b2) b189 b80 b79 b154 b3 b101
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b11 : ¬ v 11 := u3x0 (d20398 v h) (neg2 b22) (neg2 b2)
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b43 : ¬ v 43 := u7x0 (d17845 v h) (neg2 b8) (neg2 b35) b25 b115 (neg2 b6) b79
  exact u3x3 h.g22.c3148 (neg2 b107) (neg2 b87) b43

theorem d20869 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 124 ∨ ¬ v 79 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u4x1 (d19084 v h) (neg2 b78) (neg2 b79) b25
  have b76 : v 76 := u9x8 (d20680 v h) (neg2 b26) b153 (neg2 b29) (neg2 b79) b189 b85 (neg2 b78) (neg2 b2)
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  exact u10x10 (d20519 v h) (neg2 b26) (neg2 b79) b41 b160 b124 b196 b3 b106 (neg2 b76) b25

theorem d20870 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 176 ∨ v 219 ∨ v 210 ∨ v 34 ∨ ¬ v 116 ∨ v 3 ∨ v 41 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b240 : v 240 := u4x0 (d8044 v h) b25 b49 b41
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b374 : v 374 := u5x3 (d17084 v h) (neg2 b230) b34 (neg2 b84) b373
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b218 : v 218 := u4x2 (d17264 v h) b89 (neg2 b220) b219
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b4 : v 4 := u5x0 (d18693 v h) b307 (neg2 b230) b3 (neg2 b70)
  have b308 : v 308 := u5x1 (d16964 v h) b176 b305 b307 (neg2 b70)
  have b52 : v 52 := u5x1 (d17004 v h) (neg2 b240) (neg2 b90) b324 b323
  have b8 : v 8 := u3x2 h.g48.c6822 (neg2 b308) (neg2 b240)
  exact u4x4 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50) (neg2 b52)

theorem d20871 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 218 ∨ ¬ v 73 ∨ v 255 ∨ v 219 ∨ v 107 ∨ v 373 ∨ ¬ v 84 ∨ ¬ v 70 ∨ ¬ v 2 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b220 : ¬ v 220 := u5x2 (d17267 v h) b24 (neg2 b73) b218 b219
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b256 : v 256 := u4x0 (d17083 v h) (neg2 b84) b374 b373
  have b254 : v 254 := u5x3 (d17315 v h) b24 (neg2 b73) (neg2 b256) b255
  have b74 : ¬ v 74 := u3x1 h.g33.c4107 (neg2 b254) b24
  have b16 : v 16 := u3x2 h.g33.c4106 (neg2 b254) (neg2 b70)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : ¬ v 5 := u4x0 h.g0.c18 (neg2 b15) (neg2 b6) (neg2 b16)
  exact u3x3 (d17352 v h) b5 b106 b107

theorem d20872 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ v 34 ∨ ¬ v 116 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ ¬ v 17 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b79 : v 79 := u9x0 (d20868 v h) (neg2 b116) b3 (neg2 b2) b41 b80 (neg2 b17) b189 b25
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b78 : ¬ v 78 := u8x0 (d20869 v h) b124 (neg2 b79) b3 (neg2 b2) b41 b189 b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b175 : ¬ v 175 := u2x0 h.g27.c3598 b88
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u6x3 (d20629 v h) (neg2 b26) b189 b153 (neg2 b29) (neg2 b2)
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b32 : ¬ v 32 := u6x0 (d18986 v h) b189 (neg2 b29) (neg2 b26) (neg2 b2) b153
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b174 : ¬ v 174 := u3x0 h.g27.c3594 (neg2 b79) b30
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b73 : v 73 := u5x1 h.g15.c1703 b27 b30 (neg2 b79) b32
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  have b156 : v 156 := u12x5 (d19302 v h) (neg2 b158) b153 (neg2 b2) (neg2 b37) (neg2 b116) b80 b189 b41 b78 b77 b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b49 : v 49 := u9x0 (d20870 v h) b176 b219 b210 b34 (neg2 b116) b3 b41 b25
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b15 : ¬ v 15 := u11x0 (d20871 v h) b218 (neg2 b73) b255 b219 b107 b373 (neg2 b84) (neg2 b70) (neg2 b2) (neg2 b6)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b220 : ¬ v 220 := u4x1 (d17265 v h) b15 b218 b219
  have b66 : ¬ v 66 := u5x2 (d16815 v h) b219 b15 b183 b255
  have b374 : ¬ v 374 := u2x0 h.g55.c7365 b220
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b230 : ¬ v 230 := u5x0 (d17084 v h) b34 (neg2 b84) b374 b373
  have b256 : v 256 := u4x0 (d17083 v h) (neg2 b84) b374 b373
  have b42 : ¬ v 42 := u4x2 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g7.c641 (neg2 b37) (neg2 b40) (neg2 b45)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  exact u5x5 (d17042 v h) (neg2 b256) b48 (neg2 b87) b348 b349

theorem d20875 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 26 ∨ v 3 ∨ v 41 ∨ v 189 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u6x1 (d20498 v h) (neg2 b27) (neg2 b26) b41 b3 b25
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d20876 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 50 ∨ v 3 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  exact u4x4 (d9959 v h) b50 (neg2 b230) b49 (neg2 b158)

theorem d20877 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 107 ∨ v 27 ∨ v 78 ∨ v 72 ∨ v 3 ∨ ¬ v 2 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b43 : v 43 := u8x4 (d18718 v h) b80 b78 (neg2 b6) b27 b77 (neg2 b70) b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b51 : ¬ v 51 := u7x0 (d10878 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  exact u5x5 h.g38.c4834 b27 b35 b168 b51 b59

theorem d20878 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 35 ∨ ¬ v 5 ∨ v 27 ∨ v 78 ∨ ¬ v 70 ∨ v 80 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b6 : v 6 := u2x0 (d20867 v h) b25
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : v 8 := u10x1 (d18610 v h) b77 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u8x2 (d12459 v h) (neg2 b51) (neg2 b8) b80 (neg2 b6) (neg2 b5) b78 b77
  exact u4x4 (d7904 v h) b80 b13 b78 b7

end Cached8101.EightSquare
