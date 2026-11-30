import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup45

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21715 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 374 ∨ ¬ v 37 ∨ ¬ v 10 ∨ v 42 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 349 ∨ v 41 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b69 : ¬ v 69 := u14x3 (d21528 v h) b101 (neg2 b70) b71 b81 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 (neg2 b3) (neg2 b17)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b49 : ¬ v 49 := u6x0 (d21517 v h) (neg2 b30) b71 b69 (neg2 b24) (neg2 b17)
  have b39 : v 39 := u5x1 (d17088 v h) (neg2 b252) (neg2 b84) b374 b373
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b77 : v 77 := u10x0 (d21524 v h) (neg2 b116) (neg2 b156) b101 (neg2 b70) (neg2 b24) b79 (neg2 b2) (neg2 b3) (neg2 b17)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  have b31 : ¬ v 31 := u4x1 h.g6.c530 (neg2 b30) (neg2 b38) (neg2 b39)
  have b215 : ¬ v 215 := u2x0 h.g30.c3855 b92
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b143 : ¬ v 143 := u3x0 h.g25.c3395 (neg2 b80) b31
  exact u9x9 (d19637 v h) b31 b143 b215 b251 b180 b250 b214 (neg2 b77) b142

theorem d21716 (v : Nat → Prop) (h : Inputs v) : v 87 ∨ v 171 ∨ v 86 ∨ v 15 ∨ v 377 ∨ v 376 ∨ v 85 ∨ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : ¬ v 87 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u4x4 (d16909 v h) b274 b275 (neg2 b256) b15

theorem d21717 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 10 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b42 : ¬ v 42 := u13x0 (d21714 v h) (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b321 b349 b377 b293 b41 (neg2 b3) (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b87 : v 87 := u8x0 (d21716 v h) b171 b86 b15 b377 b376 b85 b275
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b33 : ¬ v 33 := u4x2 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b158 : ¬ v 158 := u15x0 (d21715 v h) b374 (neg2 b37) (neg2 b10) b42 (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b349 b41 b21 (neg2 b3) (neg2 b17)
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21718 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 37 ∨ v 68 ∨ ¬ v 84 ∨ v 187 ∨ v 67 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : v 66 := u5x2 h.g15.c1816 b33 b37 b67 b68
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  exact u4x4 (d17218 v h) (neg2 b66) b188 b187 (neg2 b189)

theorem d21719 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b42 : ¬ v 42 := u13x0 (d21714 v h) (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b321 b349 b377 b293 b41 (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b87 : v 87 := u8x0 (d21716 v h) b171 b86 b15 b377 b376 b85 b275
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b37 : ¬ v 37 := u9x0 (d21717 v h) (neg2 b10) b34 (neg2 b2) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  have b33 : v 33 := u7x0 (d21718 v h) b37 b68 (neg2 b84) b187 b67 (neg2 b189)
  have b8 : ¬ v 8 := u4x1 h.g3.c255 (neg2 b3) (neg2 b33) (neg2 b36)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b71 : v 71 := u7x0 (d21531 v h) b69 b40 (neg2 b33) (neg2 b80) b34 b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  exact u11x11 (d21532 v h) (neg2 b71) b226 b190 b40 (neg2 b70) b16 b229 b193 b157 b154 b4

theorem d21720 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 37 ∨ ¬ v 29 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : ¬ v 33 := u4x2 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b69 : ¬ v 69 := u14x3 (d21528 v h) b101 (neg2 b70) b71 b81 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 (neg2 b3) (neg2 b17)
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d21721 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 29 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b10 : ¬ v 10 := u8x0 (d21719 v h) b34 (neg2 b2) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b42 : ¬ v 42 := u13x0 (d21714 v h) (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b321 b349 b377 b293 b41 (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b33 : ¬ v 33 := u4x2 h.g6.c508 (neg2 b25) (neg2 b29) (neg2 b37)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b156 : ¬ v 156 := u12x0 (d21720 v h) (neg2 b37) (neg2 b29) (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b41 b21 (neg2 b3) (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b87 : ¬ v 87 := u3x1 h.g23.c3247 (neg2 b120) b42
  have b69 : ¬ v 69 := u14x3 (d21528 v h) b101 (neg2 b70) b71 b81 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) b21 (neg2 b3) (neg2 b17)
  have b171 : v 171 := u8x1 (d21716 v h) b87 b86 b15 b377 b376 b85 b275
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b72 : ¬ v 72 := u3x1 h.g27.c3575 (neg2 b171) b10
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d21722 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 37 ∨ ¬ v 8 ∨ v 67 ∨ v 82 ∨ v 79 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  have b33 : v 33 := u7x0 (d21718 v h) b37 b68 (neg2 b84) b187 b67 (neg2 b189)
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d21723 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 167 ∨ ¬ v 8 ∨ v 10 ∨ v 230 ∨ v 86 ∨ v 67 ∨ v 82 ∨ v 32 ∨ v 79 ∨ v 157 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 189 ∨ v 4 ∨ ¬ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b167 : ¬ v 167 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b87 : ¬ v 87 := u9x0 (d21722 v h) b37 (neg2 b8) b67 b82 b79 b41 (neg2 b189) (neg2 b3)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b168 : ¬ v 168 := u5x1 (d17176 v h) b85 b167 b165 b166
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b194 : v 194 := u5x3 h.g40.c5233 b10 b37 b158 b230
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u3x0 h.g46.c6527 (neg2 b256) b32
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  exact u5x5 (d17383 v h) b26 (neg2 b122) b271 b272 b270

theorem d21724 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 116 ∨ v 192 ∨ v 120 ∨ v 29 ∨ ¬ v 37 ∨ v 10 ∨ v 230 ∨ ¬ v 24 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b8 : v 8 := u5x0 h.g12.c1248 b10 b78 b79 b16
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b77 : v 77 := u10x0 (d21524 v h) (neg2 b116) (neg2 b156) b101 (neg2 b70) (neg2 b24) b79 (neg2 b2) (neg2 b3) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b136 : ¬ v 136 := u5x2 (d17129 v h) b10 (neg2 b70) b135 b134
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b81 : v 81 := u16x7 (d21527 v h) (neg2 b158) b101 (neg2 b70) b71 (neg2 b8) b190 b226 (neg2 b24) (neg2 b80) b79 b34 b41 (neg2 b2) (neg2 b3) (neg2 b17)
  have b45 : v 45 := u11x4 (d21670 v h) (neg2 b156) b118 b82 b34 (neg2 b70) b136 b207 b243 b121 b10
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b38 : v 38 := u5x2 h.g16.c1889 b34 (neg2 b81) b71 (neg2 b84)
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d21725 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 2 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b42 : ¬ v 42 := u13x0 (d21714 v h) (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b321 b349 b377 b293 b41 (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b10 : ¬ v 10 := u8x0 (d21719 v h) b34 (neg2 b2) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b8 : v 8 := u5x0 h.g12.c1248 b10 b78 b79 b16
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b37 : v 37 := u17x0 (d21723 v h) b167 (neg2 b8) b10 b230 b86 b67 b82 b32 b79 b157 (neg2 b70) b41 (neg2 b189) b4 (neg2 b3) b26
  have b29 : ¬ v 29 := u9x1 (d21721 v h) (neg2 b37) b34 (neg2 b2) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b87 : v 87 := u8x0 (d21716 v h) b171 b86 b15 b377 b376 b85 b275
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b158 : ¬ v 158 := u16x0 (d21724 v h) (neg2 b116) b192 b120 b29 (neg2 b37) b10 b230 (neg2 b24) b34 (neg2 b2) (neg2 b80) (neg2 b70) b41 (neg2 b3) (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b36 : v 36 := u5x0 h.g17.c2033 (neg2 b81) b78 b79 (neg2 b84)
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d21726 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 24 ∨ v 79 ∨ ¬ v 34 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  exact u5x5 h.g18.c2386 b44 b45 b78 b79 b48

theorem d21727 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 230 ∨ v 42 ∨ v 285 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 15 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 349 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b71 : ¬ v 71 := u11x0 (d21532 v h) b226 b190 b40 (neg2 b70) b16 b229 b193 b157 b154 b4
  have b30 : v 30 := u5x2 h.g14.c1646 b26 (neg2 b77) b71 b32
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b184 : ¬ v 184 := u5x2 h.g44.c6163 b16 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b158 : v 158 := u5x2 h.g44.c6208 b16 b40 b194 b230
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b370 : ¬ v 370 := u2x0 h.g54.c7332 b184
  have b153 : ¬ v 153 := u15x10 (d21588 v h) (neg2 b158) b285 b86 (neg2 b37) (neg2 b77) b380 b15 b101 (neg2 b24) (neg2 b80) (neg2 b34) b41 (neg2 b3) (neg2 b17)
  have b220 : ¬ v 220 := u4x2 (d19520 v h) b40 b15 b153
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b31 : v 31 := u6x1 (d17077 v h) (neg2 b252) b371 b369 (neg2 b80) b370
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b46)
  exact u5x5 h.g43.c5848 b14 b122 b47 b194 (neg2 b252)

theorem d21728 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b34 : v 34 := u7x0 (d21725 v h) (neg2 b2) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b77 : v 77 := u5x1 h.g16.c2007 b36 b78 b79 b40
  have b9 : ¬ v 9 := u4x1 h.g1.c94 (neg2 b2) (neg2 b34) (neg2 b37)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b42 : ¬ v 42 := u5x0 (d21726 v h) (neg2 b24) b79 (neg2 b34) (neg2 b2)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b230 : ¬ v 230 := u9x0 (d12766 v h) b377 b349 b42 b293 b376 b348 b292 b101
  have b87 : ¬ v 87 := u15x0 (d21727 v h) b230 b42 b285 (neg2 b77) (neg2 b37) b15 (neg2 b24) (neg2 b34) (neg2 b80) (neg2 b70) b349 b41 (neg2 b3) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b171 : v 171 := u8x1 (d21716 v h) b87 b86 b15 b377 b376 b85 b275
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b29 : v 29 := u3x2 h.g27.c3577 (neg2 b171) (neg2 b80)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b194 : v 194 := u5x3 h.g44.c6208 b16 b40 b158 b230
  have b274 : v 274 := u4x0 (d16909 v h) b275 (neg2 b256) b15
  have b308 : ¬ v 308 := u3x0 h.g49.c6825 (neg2 b256) b16
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  exact u6x6 (d16967 v h) b10 (neg2 b172) b308 b305 b307 (neg2 b70)

theorem d21729 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 40 ∨ ¬ v 37 ∨ ¬ v 53 ∨ v 56 ∨ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b36 : v 36 := u5x0 h.g16.c2007 b77 b78 b79 b40
  have b52 : v 52 := u5x0 h.g20.c2657 b77 b78 b79 b56
  exact u4x4 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b52) (neg2 b53)

theorem d21730 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 90 ∨ ¬ v 53 ∨ v 323 ∨ ¬ v 84 ∨ v 147 ∨ v 134 ∨ v 56 ∨ v 194 ∨ v 82 ∨ v 34 ∨ ¬ v 45 ∨ v 71 ∨ v 146 ∨ v 16 ∨ v 32 ∨ ¬ v 244 ∨ v 79 ∨ v 230 ∨ v 122 ∨ ¬ v 80 ∨ v 4 ∨ ¬ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b40 : ¬ v 40 := u4x1 h.g7.c641 (neg2 b37) (neg2 b45) (neg2 b48)
  have b77 : v 77 := u6x0 (d21729 v h) b40 (neg2 b37) (neg2 b53) b56 b79
  have b30 : v 30 := u5x2 h.g14.c1646 b26 (neg2 b77) b71 b32
  have b148 : ¬ v 148 := u5x2 (d17158 v h) (neg2 b77) b32 b147 b146
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b29 : ¬ v 29 := u6x1 (d21619 v h) (neg2 b30) b194 b230 b122 (neg2 b3)
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b371 : v 371 := u6x2 (d17081 v h) (neg2 b244) b29 b369 (neg2 b80) b370
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b220 : v 220 := u2x1 h.g54.c7340 (neg2 b371)
  have b248 : v 248 := u4x0 (d16999 v h) (neg2 b90) b324 b323
  have b69 : v 69 := u5x1 h.g15.c1862 b34 b38 b71 (neg2 b84)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b279 : ¬ v 279 := u3x0 h.g46.c6585 (neg2 b220) b16
  have b280 : ¬ v 280 := u3x0 h.g46.c6591 (neg2 b248) b12
  exact u6x6 (d16919 v h) b4 (neg2 b158) b279 (neg2 b69) b277 b280

theorem d21731 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 146 ∨ ¬ v 156 ∨ ¬ v 24 ∨ v 79 ∨ v 2 ∨ ¬ v 80 ∨ v 41 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b45 : v 45 := u5x1 (d17045 v h) (neg2 b244) (neg2 b87) b348 b349
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b56 : ¬ v 56 := u3x1 (d20401 v h) (neg2 b50) (neg2 b24)
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b188 : ¬ v 188 := u2x0 h.g28.c3681 b92
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b37 : ¬ v 37 := u24x0 (d21730 v h) (neg2 b90) (neg2 b53) b323 (neg2 b84) b147 b134 b56 b194 b82 b34 (neg2 b45) b71 b146 b16 b32 (neg2 b244) b79 b230 b122 (neg2 b80) b4 (neg2 b3) b26
  have b8 : ¬ v 8 := u9x2 (d21722 v h) (neg2 b87) b37 b67 b82 b79 b41 (neg2 b189) (neg2 b3)
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  exact u7x7 (d21531 v h) b71 b69 b40 (neg2 b33) (neg2 b80) b34 b26

theorem d21732 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21713 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b2 : ¬ v 2 := u6x0 (d21728 v h) (neg2 b70) b41 b21 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b146 : ¬ v 146 := u3x0 h.g25.c3410 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b383 : ¬ v 383 := u2x0 h.g56.c7440 b184
  have b34 : v 34 := u10x0 (d21731 v h) b146 (neg2 b156) (neg2 b24) b79 b2 (neg2 b80) b41 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b42 : ¬ v 42 := u7x0 (d21616 v h) (neg2 b37) (neg2 b87) (neg2 b24) b41 (neg2 b34) b66
  have b58 : ¬ v 58 := u7x0 (d21444 v h) b67 (neg2 b37) (neg2 b24) (neg2 b34) b66 (neg2 b17)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b77 : v 77 := u7x6 (d19310 v h) (neg2 b57) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3)
  have b243 : v 243 := u4x2 (d17288 v h) b94 (neg2 b244) b242
  have b30 : v 30 := u5x2 h.g14.c1646 b26 (neg2 b77) b71 b32
  have b29 : v 29 := u3x2 h.g32.c4041 (neg2 b243) (neg2 b80)
  exact u6x6 (d21619 v h) (neg2 b30) (neg2 b29) b194 b230 b122 (neg2 b3)

theorem d21733 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 23 ∨ v 77 ∨ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b34 : v 34 := u6x3 (d21572 v h) b77 (neg2 b23) b80 (neg2 b2) b26
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  exact u4x4 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34) (neg2 b36)

theorem d21734 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 101 ∨ v 21 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  exact u5x5 (d21733 v h) b80 (neg2 b23) b77 b26 (neg2 b2)

theorem d21735 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b70 : ¬ v 70 := u5x0 (d21732 v h) b41 b21 b20 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b80 : v 80 := u5x0 (d21734 v h) (neg2 b101) b21 b20 b26
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b158 : ¬ v 158 := u9x0 (d21580 v h) (neg2 b80) (neg2 b79) b34 b85 (neg2 b2) b21 b20 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b28 : ¬ v 28 := u6x0 (d21229 v h) b230 b194 (neg2 b29) b158 (neg2 b3)
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : ¬ v 204 := u5x3 (d17232 v h) b89 b203 b201 b202
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d21736 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ ¬ v 86 ∨ v 342 ∨ v 370 ∨ ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 193 ∨ ¬ v 80 ∨ v 192 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 190 ∨ v 81 ∨ v 89 ∨ ¬ v 2 ∨ v 321 ∨ v 320 ∨ v 85 ∨ v 21 ∨ v 275 ∨ ¬ v 3 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b248 : v 248 := u4x0 (d16992 v h) (neg2 b86) b320 b321
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b30 : v 30 := u13x0 (d21590 v h) b342 b370 (neg2 b74) b89 (neg2 b79) (neg2 b80) b274 b81 b85 (neg2 b2) b21 b20
  have b45 : v 45 := u5x1 (d16997 v h) (neg2 b244) (neg2 b86) b320 b321
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b46 : ¬ v 46 := u4x3 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b194 : v 194 := u5x3 h.g42.c5577 b12 b38 b46 (neg2 b248)
  exact u6x6 (d16897 v h) b42 (neg2 b86) (neg2 b194) b190 b192 b193

theorem d21737 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 37 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u5x0 (d21735 v h) b41 b21 b20 (neg2 b17)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b70 : ¬ v 70 := u5x0 (d21732 v h) b41 b21 b20 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b80 : v 80 := u5x0 (d21734 v h) (neg2 b101) b21 b20 b26
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b274 : v 274 := u23x0 (d21736 v h) (neg2 b86) b342 b370 (neg2 b37) (neg2 b34) (neg2 b29) b193 (neg2 b80) b192 (neg2 b74) (neg2 b79) b190 b81 b89 (neg2 b2) b321 b320 b85 b21 b275 (neg2 b3) b20
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b271 : ¬ v 271 := u6x1 (d15085 v h) (neg2 b29) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : v 272 := u5x3 (d17383 v h) b26 (neg2 b122) b271 b270
  exact u2x2 (d7544 v h) (neg2 b272) b267

theorem d21738 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u5x0 (d21735 v h) b41 b21 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b70 : ¬ v 70 := u5x0 (d21732 v h) b41 b21 b20 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b80 : v 80 := u5x0 (d21734 v h) (neg2 b101) b21 b20 b26
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b158 : ¬ v 158 := u6x0 (d21737 v h) (neg2 b37) b41 b21 b20 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u3x2 (d20380 v h) (neg2 b35) (neg2 b34)
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  exact u5x5 (d18143 v h) (neg2 b80) (neg2 b79) b5 b27 b19

theorem d21739 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 86 ∨ v 342 ∨ v 370 ∨ v 37 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 81 ∨ v 89 ∨ ¬ v 2 ∨ v 321 ∨ v 320 ∨ v 85 ∨ v 21 ∨ v 275 ∨ ¬ v 3 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b248 : v 248 := u4x0 (d16992 v h) (neg2 b86) b320 b321
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b30 : v 30 := u13x0 (d21590 v h) b342 b370 (neg2 b74) b89 (neg2 b79) (neg2 b80) b274 b81 b85 (neg2 b2) b21 b20
  have b45 : v 45 := u5x1 (d16997 v h) (neg2 b244) (neg2 b86) b320 b321
  have b53 : v 53 := u5x3 h.g41.c5321 b21 b37 b163 (neg2 b244)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b45)
  have b54 : ¬ v 54 := u4x3 h.g7.c583 (neg2 b29) (neg2 b30) (neg2 b53)
  exact u5x5 h.g41.c5529 b12 b122 b46 b54 (neg2 b248)

theorem d21740 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 37 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 79 ∨ ¬ v 106 ∨ v 81 ∨ v 89 ∨ v 118 ∨ ¬ v 2 ∨ v 321 ∨ v 320 ∨ v 85 ∨ v 21 ∨ v 275 ∨ ¬ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b122 : v 122 := u20x0 (d21739 v h) (neg2 b86) b342 b370 b37 b6 (neg2 b29) (neg2 b80) (neg2 b74) (neg2 b79) b81 b89 (neg2 b2) b321 b320 b85 b21 b275 (neg2 b3) b20
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b42 : v 42 := u6x0 (d16882 v h) (neg2 b86) (neg2 b122) b121 b120 b118
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d21741 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b70 : ¬ v 70 := u5x0 (d21732 v h) b41 b21 b20 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b80 : v 80 := u5x0 (d21734 v h) (neg2 b101) b21 b20 b26
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b34 : v 34 := u5x0 (d21735 v h) b41 b21 b20 (neg2 b17)
  have b37 : ¬ v 37 := u5x0 (d21738 v h) b41 b21 b20 (neg2 b17)
  have b158 : ¬ v 158 := u20x0 (d21740 v h) b37 (neg2 b34) b6 (neg2 b29) (neg2 b80) (neg2 b79) (neg2 b106) b81 b89 b118 (neg2 b2) b321 b320 b85 b21 b275 (neg2 b3) b20 b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  exact u5x5 h.g40.c5234 b10 b37 b158 b194 (neg2 b244)

theorem d21742 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b41 : v 41 := u4x0 (d21741 v h) b21 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : ¬ v 101 := u5x1 (d21734 v h) b80 b21 b20 b26
  have b2 : ¬ v 2 := u6x2 (d21594 v h) b80 (neg2 b41) b21 b20 (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : v 261 := u8x2 (d21621 v h) b80 (neg2 b41) (neg2 b70) b154 b21 b20 (neg2 b17)
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21743 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u4x0 (d21742 v h) b21 b20 (neg2 b17)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b41 : v 41 := u4x0 (d21741 v h) b21 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : v 79 := u6x0 (d21595 v h) (neg2 b41) (neg2 b2) b21 b20 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b85 : ¬ v 85 := u8x0 (d21596 v h) (neg2 b79) (neg2 b80) b42 (neg2 b41) b4 (neg2 b3) b26
  have b34 : v 34 := u9x0 (d21597 v h) b85 (neg2 b79) (neg2 b80) b42 (neg2 b2) b21 b20 (neg2 b17)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b70 : ¬ v 70 := u7x2 (d15391 v h) b4 (neg2 b80) b118 (neg2 b79) b26 b154
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u5x1 h.g14.c1603 b26 b70 (neg2 b79) (neg2 b80)
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u13x0 (d21598 v h) b45 b10 b190 b226 b118 b192 b120 b228 b229 b193 b121 b42
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b27 : v 27 := u6x0 (d20767 v h) (neg2 b163) b160 (neg2 b79) (neg2 b80) b85
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  exact u5x5 h.g40.c5234 b10 b37 b158 b194 (neg2 b244)

theorem d21744 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b41 : v 41 := u4x0 (d21741 v h) b21 b20 (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b80 : v 80 := u4x0 (d21742 v h) b21 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b2 : ¬ v 2 := u4x0 (d21743 v h) b21 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b156 : v 156 := u6x1 (d18009 v h) b2 b101 b157 (neg2 b41) (neg2 b3)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d21745 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 118 ∨ v 34 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b42 : v 42 := u10x1 (d21642 v h) (neg2 b157) b34 (neg2 b70) (neg2 b2) b41 b80 (neg2 b21) b20 (neg2 b17)
  have b45 : v 45 := u11x2 (d21626 v h) (neg2 b157) b118 b34 (neg2 b70) b206 b242 b120 b136 b10 b4
  exact u3x3 (d20377 v h) (neg2 b21) (neg2 b45) (neg2 b42)

theorem d21746 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 146 ∨ v 229 ∨ v 193 ∨ v 158 ∨ v 81 ∨ ¬ v 70 ∨ v 85 ∨ ¬ v 79 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : ¬ v 23 := fun z => rejected (Or.inl z)
  have b146 : ¬ v 146 := fun z => rejected (Or.inr (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b16 : v 16 := u10x0 (d21535 v h) b230 b194 b158 (neg2 b77) (neg2 b38) (neg2 b30) (neg2 b70) (neg2 b79) b85
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x0 (d21536 v h) b32 (neg2 b261) b24 b26
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b74 : ¬ v 74 := u10x0 (d21640 v h) b148 b24 b32 b184 (neg2 b77) (neg2 b70) (neg2 b79) (neg2 b3) (neg2 b17)
  have b27 : v 27 := u5x0 h.g14.c1685 b73 b74 (neg2 b79) b32
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d21747 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 81 ∨ v 34 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b157 : ¬ v 157 := u9x0 (d21745 v h) b118 b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b42 : ¬ v 42 := u20x0 (d21701 v h) b81 (neg2 b30) (neg2 b2) b34 (neg2 b23) (neg2 b79) b80 (neg2 b70) b321 b349 b377 b293 b376 b348 b320 b292 b85 (neg2 b3) (neg2 b17)
  have b77 : v 77 := u5x2 (d21733 v h) b80 (neg2 b23) b26 (neg2 b2)
  exact u11x11 (d21643 v h) (neg2 b77) b158 b42 b34 (neg2 b70) (neg2 b79) b136 b41 (neg2 b21) (neg2 b3) (neg2 b17)

theorem d21748 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 34 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b157 : ¬ v 157 := u9x0 (d21745 v h) b118 b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b23 : ¬ v 23 := u9x0 (d21747 v h) b81 b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b146 : v 146 := u12x1 (d21746 v h) b23 b229 b193 b158 b81 (neg2 b70) b85 (neg2 b79) b80 b20 (neg2 b17)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b82 : v 82 := u2x1 h.g25.c3408 (neg2 b146)
  exact u3x3 (d12727 v h) b34 b101 (neg2 b82)

theorem d21749 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 34 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b81 : v 81 := u8x0 (d21748 v h) b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b118 : v 118 := u9x1 (d21745 v h) (neg2 b157) b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b23 : ¬ v 23 := u6x4 (d21703 v h) (neg2 b81) (neg2 b30) b72 b34 (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d21750 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 158 ∨ v 37 ∨ v 190 ∨ v 226 ∨ v 34 ∨ ¬ v 70 ∨ v 192 ∨ v 228 ∨ v 10 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g40.c5233 b10 b37 b158 b194 b230

theorem d21751 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b81 : v 81 := u8x0 (d21748 v h) b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b101 : ¬ v 101 := u3x0 h.g22.c3098 (neg2 b81) b34
  have b226 : ¬ v 226 := u3x0 h.g31.c3927 (neg2 b81) b34
  have b190 : ¬ v 190 := u3x0 h.g28.c3695 (neg2 b81) b34
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b157 : ¬ v 157 := u8x0 (d21749 v h) b34 (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b84 : ¬ v 84 := u11x0 (d21750 v h) b158 b37 b190 b226 b34 (neg2 b70) b192 b228 b10 b4
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  exact u7x7 (d12514 v h) b78 (neg2 b3) (neg2 b17) (neg2 b83) b80 (neg2 b33) b77

theorem d21752 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 256 ∨ v 116 ∨ v 12 ∨ v 318 ∨ v 37 ∨ v 33 ∨ ¬ v 34 ∨ v 9 ∨ ¬ v 2 ∨ v 10 ∨ v 303 ∨ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b66 : ¬ v 66 := u5x2 (d16958 v h) (neg2 b244) b9 b302 b303
  have b40 : ¬ v 40 := u4x3 h.g1.c97 (neg2 b2) (neg2 b15) (neg2 b34)
  exact u8x8 (d14427 v h) b37 b318 b40 (neg2 b244) b33 b317 b66 b116

theorem d21753 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 12 ∨ v 318 ∨ v 37 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 70 ∨ v 377 ∨ v 41 ∨ v 242 ∨ v 170 ∨ v 120 ∨ v 156 ∨ v 9 ∨ ¬ v 2 ∨ v 10 ∨ v 29 ∨ v 303 ∨ v 275 ∨ v 4 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b261 : v 261 := u13x0 (d21752 v h) (neg2 b256) b116 b12 b318 b37 b33 (neg2 b34) b9 (neg2 b2) b10 b303 b275
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21754 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 41 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b34 : v 34 := u7x0 (d21751 v h) (neg2 b70) b41 (neg2 b2) b80 b20 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b158 : ¬ v 158 := u21x0 (d21753 v h) b12 b318 b37 b33 (neg2 b34) (neg2 b70) b377 b41 b242 b170 b120 b156 b9 (neg2 b2) b10 b29 b303 b275 b4 b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21755 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b23 : ¬ v 23 := u5x1 (d21733 v h) b80 b77 b26 (neg2 b2)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d21756 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b77 : v 77 := u5x0 (d21755 v h) (neg2 b2) b80 b20 b26
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b41 : v 41 := u6x1 (d21754 v h) (neg2 b70) (neg2 b2) b80 b20 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b87 : ¬ v 87 := u5x3 h.g18.c2243 b42 b45 b46 b72
  have b71 : v 71 := u5x3 h.g17.c2240 b42 b45 b46 b72
  have b47 : v 47 := u5x3 h.g18.c2246 b42 b45 b46 b72
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b8 : v 8 := u5x0 h.g12.c1258 b10 (neg2 b70) (neg2 b71) b80
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b6 : v 6 := u4x0 (d17564 v h) (neg2 b71) (neg2 b70) b73
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b261 : ¬ v 261 := u10x0 (d21667 v h) b27 b28 b166 b161 b120 (neg2 b77) b42 b4 b26
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b157 : v 157 := u7x4 (d19101 v h) (neg2 b158) b156 b154 (neg2 b41) (neg2 b3) b101
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  exact u5x5 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243 b242

theorem d21757 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 53 ∨ v 82 ∨ v 49 ∨ v 41 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21758 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 49 ∨ v 41 ∨ v 2 ∨ ¬ v 21 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  have b156 : ¬ v 156 := u6x0 (d21757 v h) b53 b82 b49 b41 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b67 : v 67 := u5x3 h.g19.c2466 b49 b53 b66 b68
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d21759 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 90 ∨ v 37 ∨ v 33 ∨ v 41 ∨ v 2 ∨ ¬ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b188 : v 188 := u4x1 (d17216 v h) b90 b187 (neg2 b189)
  exact u2x2 (d16352 v h) (neg2 b68) (neg2 b188)

theorem d21760 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 41 ∨ v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : ¬ v 2 := u4x0 (d21756 v h) b80 b20 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b49 : ¬ v 49 := u8x0 (d18175 v h) (neg2 b21) (neg2 b8) b79 b80 b78 (neg2 b17) (neg2 b3)
  have b34 : v 34 := u6x0 (d21758 v h) b49 b41 b2 (neg2 b21) b4
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b50 : ¬ v 50 := u5x0 (d21660 v h) b79 (neg2 b34) b80 (neg2 b21)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b156 : ¬ v 156 := u7x0 (d21759 v h) b90 b37 b33 b41 b2 (neg2 b189)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b187 : v 187 := u4x2 (d17216 v h) b90 b188 (neg2 b189)
  exact u2x2 (d16348 v h) (neg2 b187) (neg2 b67)

theorem d21761 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b243 : v 243 := u5x3 (d17289 v h) b10 (neg2 b70) (neg2 b244) b242
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b45 : v 45 := u3x2 h.g32.c4043 (neg2 b243) (neg2 b88)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b42 : ¬ v 42 := u3x2 (d20377 v h) (neg2 b21) (neg2 b45)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b67 : v 67 := u5x3 h.g20.c2792 b57 b61 b66 (neg2 b96)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b9 : v 9 := u5x1 (d17010 v h) (neg2 b244) (neg2 b67) b330 b331
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d21762 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b2 : ¬ v 2 := u4x0 (d21756 v h) b80 b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u4x0 (d21761 v h) b2 b20 (neg2 b17)
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  exact u5x5 (d21760 v h) b79 b41 b80 b20 (neg2 b17)

theorem d21763 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 68 ∨ v 101 ∨ v 67 ∨ ¬ v 21 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  exact u5x5 h.g19.c2475 b49 b53 (neg2 b90) b67 b68

theorem d21764 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 34 ∨ v 101 ∨ v 41 ∨ v 67 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b90 : ¬ v 90 := u6x0 (d21763 v h) b68 b101 b67 (neg2 b21) (neg2 b17)
  have b188 : v 188 := u4x1 (d17216 v h) b90 b187 (neg2 b189)
  have b33 : v 33 := u3x2 h.g28.c3686 (neg2 b188) (neg2 b84)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u5x5 h.g16.c1916 b34 b37 b38 b71 (neg2 b84)

theorem d21765 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 34 ∨ v 101 ∨ v 41 ∨ v 9 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b156 : ¬ v 156 := u7x0 (d21764 v h) b34 b101 b41 b67 b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b68 : ¬ v 68 := u9x0 (d21676 v h) (neg2 b120) b82 (neg2 b70) b9 b41 b171 b10 (neg2 b17)
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b90 : ¬ v 90 := u6x0 (d21763 v h) b68 b101 b67 (neg2 b21) (neg2 b17)
  have b188 : v 188 := u4x1 (d17216 v h) b90 b187 (neg2 b189)
  have b84 : ¬ v 84 := u3x1 h.g28.c3686 (neg2 b188) b33
  have b88 : ¬ v 88 := u3x1 h.g28.c3687 (neg2 b188) b41
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  exact u3x3 (d20377 v h) (neg2 b21) (neg2 b45) (neg2 b42)

theorem d21766 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 37 ∨ ¬ v 70 ∨ v 171 ∨ v 243 ∨ v 10 ∨ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d21767 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 79 ∨ v 41 ∨ v 9 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b67 : ¬ v 67 := u7x0 (d21674 v h) (neg2 b70) b9 b171 b207 b243 b10
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b156 : ¬ v 156 := u7x0 (d21764 v h) b34 b101 b41 b67 b20 (neg2 b17)
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b33 : v 33 := u7x0 (d21765 v h) b34 b101 b41 b9 b20 (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33)
  have b83 : ¬ v 83 := u7x0 (d21766 v h) b37 (neg2 b70) b171 b243 b10 b275
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b77 : ¬ v 77 := u3x1 h.g23.c3230 (neg2 b118) b26
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  have b8 : v 8 := u8x1 (d15433 v h) b77 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  exact u4x4 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33) (neg2 b36)

theorem d21768 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 41 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b303 : ¬ v 303 := u2x1 (d16344 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b83 : ¬ v 83 := u7x0 (d21766 v h) b37 (neg2 b70) b171 b243 b10 b275
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b66 : ¬ v 66 := u5x2 (d16958 v h) (neg2 b244) b9 b302 b303
  have b82 : ¬ v 82 := u5x4 (d16987 v h) (neg2 b244) b37 b317 b318
  have b84 : ¬ v 84 := u5x4 h.g15.c1823 b33 b37 b66 b39
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d21769 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b34 : ¬ v 34 := u5x0 (d21768 v h) b41 (neg2 b2) b20 (neg2 b17)
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  exact u6x6 (d21767 v h) b34 b79 b41 b9 b20 (neg2 b17)

theorem d21770 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b41 : v 41 := u4x0 (d21769 v h) (neg2 b2) b20 (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b34 : v 34 := u11x2 (d21694 v h) (neg2 b70) b118 b136 b45 (neg2 b41) (neg2 b80) b10 b29 (neg2 b3) (neg2 b17)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b83 : ¬ v 83 := u7x0 (d21766 v h) b37 (neg2 b70) b171 b243 b10 b275
  have b208 : ¬ v 208 := u4x0 (d19542 v h) b45 b37 b9
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b242 : v 242 := u5x4 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243
  exact u3x3 h.g32.c4035 (neg2 b242) (neg2 b87) b45

theorem d21771 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b41 : v 41 := u4x0 (d21769 v h) (neg2 b2) b20 (neg2 b17)
  have b77 : ¬ v 77 := u4x0 (d21770 v h) (neg2 b2) b20 (neg2 b17)
  have b79 : v 79 := u7x1 (d19171 v h) b78 (neg2 b41) (neg2 b17) (neg2 b3) b77 (neg2 b70)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21772 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : v 3 := u3x0 (d21504 v h) b20 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b189 : v 189 := u3x0 (d21697 v h) b20 (neg2 b17)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b21 : v 21 := u3x0 (d21744 v h) b20 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b80 : v 80 := u3x0 (d21762 v h) b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b70 : v 70 := u4x0 (d21695 v h) (neg2 b80) b29 b26
  have b2 : ¬ v 2 := u3x0 (d21771 v h) b20 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b242 : v 242 := u5x4 (d17289 v h) b10 (neg2 b70) (neg2 b244) b243
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b45 : v 45 := u3x2 h.g32.c4035 (neg2 b242) (neg2 b87)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  have b41 : ¬ v 41 := u4x2 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b45)
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b187 : ¬ v 187 := u3x0 h.g28.c3680 (neg2 b95) b57
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b34 : v 34 := u7x1 (d21764 v h) (neg2 b156) b101 b41 b67 b20 (neg2 b17)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b188 : ¬ v 188 := u2x1 (d16352 v h) (neg2 b68)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d21773 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 34 ∨ v 3 ∨ ¬ v 79 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : v 71 := u7x0 (d21474 v h) (neg2 b30) b72 b41 b34 b3 (neg2 b17)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d21774 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 77 ∨ v 237 ∨ v 201 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 79 ∨ v 7 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21775 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 34 ∨ v 3 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b194 : ¬ v 194 := u3x1 h.g47.c6646 (neg2 b287) b26
  have b204 : ¬ v 204 := u3x1 h.g47.c6648 (neg2 b287) b28
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u5x5 h.g36.c4592 b26 b34 (neg2 b158) b204 (neg2 b230)

theorem d21776 (v : Nat → Prop) (h : Inputs v) : v 285 ∨ ¬ v 77 ∨ v 34 ∨ v 3 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b285 : ¬ v 285 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b287 : ¬ v 287 := u5x0 (d21775 v h) b34 b3 b41 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b230 : ¬ v 230 := u6x1 (d16935 v h) b26 (neg2 b77) b286 b285 b287
  have b240 : ¬ v 240 := u6x0 (d16933 v h) b28 (neg2 b77) b286 b285 b287
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  exact u5x5 h.g36.c4594 b26 b34 (neg2 b158) (neg2 b194) b240

theorem d21777 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 3 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b4 : v 4 := u7x0 (d21773 v h) b34 b3 (neg2 b79) (neg2 b70) b41 (neg2 b17)
  have b8 : ¬ v 8 := u3x1 (d20416 v h) (neg2 b4) (neg2 b20)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b77 : v 77 := u5x1 h.g11.c1207 b8 (neg2 b70) b14 b80
  have b68 : ¬ v 68 := u9x0 (d21774 v h) (neg2 b77) b237 b201 b34 (neg2 b158) (neg2 b79) b7 (neg2 b17)
  have b285 : v 285 := u6x0 (d21776 v h) (neg2 b77) b34 b3 b41 (neg2 b17)
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b136 : v 136 := u2x1 h.g47.c6628 (neg2 b285)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d21778 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u7x0 (d21777 v h) b3 b80 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b189 : v 189 := u5x4 (d20912 v h) (neg2 b20) (neg2 b34) b153 (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  exact u5x5 h.g36.c4538 b26 b132 (neg2 b158) b204 (neg2 b230)

theorem d21779 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 49 ∨ v 77 ∨ ¬ v 83 ∨ ¬ v 10 ∨ ¬ v 3 ∨ v 67 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b55 : v 55 := u9x3 (d21709 v h) b77 (neg2 b83) (neg2 b53) b68 b66 b80 (neg2 b3) (neg2 b17)
  exact u4x4 h.g4.c332 (neg2 b10) (neg2 b14) (neg2 b53) (neg2 b55)

theorem d21780 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 230 ∨ ¬ v 66 ∨ v 280 ∨ v 9 ∨ ¬ v 37 ∨ v 122 ∨ ¬ v 36 ∨ v 277 ∨ v 12 ∨ v 206 ∨ v 72 ∨ ¬ v 88 ∨ ¬ v 158 ∨ v 34 ∨ v 71 ∨ v 8 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b280 : ¬ v 280 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b69 : v 69 := u5x1 h.g15.c1861 b34 b38 b71 b72
  have b208 : ¬ v 208 := u5x2 (d17242 v h) (neg2 b66) b9 b207 b206
  have b279 : v 279 := u6x2 (d16919 v h) b4 (neg2 b158) (neg2 b69) b277 b280
  exact u2x2 h.g46.c6578 (neg2 b279) b208

theorem d21781 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 168 ∨ v 341 ∨ v 342 ∨ ¬ v 79 ∨ v 132 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b343 : ¬ v 343 := u3x0 h.g52.c7110 (neg2 b194) b26
  have b240 : v 240 := u5x4 h.g35.c4531 b26 b132 b168 (neg2 b194)
  exact u6x6 (d17029 v h) (neg2 b240) b28 (neg2 b79) b341 b342 b343

theorem d21782 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 341 ∨ ¬ v 158 ∨ v 34 ∨ ¬ v 79 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b343 : v 343 := u6x5 (d17033 v h) b26 (neg2 b230) (neg2 b79) b341 b342
  exact u3x3 h.g52.c7112 (neg2 b343) (neg2 b204) b28

theorem d21783 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 66 ∨ ¬ v 37 ∨ v 230 ∨ v 194 ∨ v 122 ∨ ¬ v 36 ∨ v 277 ∨ v 12 ∨ v 206 ∨ v 242 ∨ v 72 ∨ ¬ v 88 ∨ ¬ v 158 ∨ v 34 ∨ v 71 ∨ v 8 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  have b280 : v 280 := u18x3 (d21780 v h) b194 b230 (neg2 b66) b9 (neg2 b37) b122 (neg2 b36) b277 b12 b206 b72 (neg2 b88) (neg2 b158) b34 b71 b8 b4
  have b244 : ¬ v 244 := u5x2 (d17290 v h) (neg2 b66) b9 b243 b242
  exact u2x2 h.g46.c6586 (neg2 b280) b244

theorem d21784 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 12 ∨ v 134 ∨ v 206 ∨ v 242 ∨ ¬ v 10 ∨ ¬ v 158 ∨ v 34 ∨ v 8 ∨ v 4 ∨ v 67 ∨ ¬ v 111 ∨ ¬ v 13 ∨ v 80 ∨ ¬ v 70 ∨ v 132 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b194 : ¬ v 194 := u7x0 (d21781 v h) b168 b341 b342 (neg2 b79) b132 (neg2 b17)
  have b230 : ¬ v 230 := u6x0 (d21782 v h) b341 (neg2 b158) b34 (neg2 b79) (neg2 b17)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b69 : v 69 := u5x1 h.g15.c1861 b34 b38 b71 b72
  have b14 : v 14 := u5x3 h.g11.c1234 b8 (neg2 b69) (neg2 b70) b80
  have b9 : ¬ v 9 := u4x0 h.g0.c24 (neg2 b13) (neg2 b10) (neg2 b14)
  have b37 : v 37 := u5x1 h.g16.c1915 b34 b38 b71 b72
  have b66 : ¬ v 66 := u18x1 (d21783 v h) b9 (neg2 b37) b230 b194 b122 (neg2 b36) b277 b12 b206 b242 b72 (neg2 b88) (neg2 b158) b34 b71 b8 b4
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d21785 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 158 ∨ v 34 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 111 ∨ ¬ v 13 ∨ v 80 ∨ ¬ v 70 ∨ v 132 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b82 : v 82 := u18x0 (d21784 v h) b12 b134 b206 b242 (neg2 b10) (neg2 b158) b34 b8 b4 b67 (neg2 b111) (neg2 b13) b80 (neg2 b70) b132 b41 (neg2 b17)
  have b101 : v 101 := u3x1 (d12727 v h) b34 (neg2 b82)
  have b37 : v 37 := u5x1 h.g16.c1906 b34 (neg2 b82) b71 b72
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d21786 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 31 ∨ v 10 ∨ v 275 ∨ ¬ v 158 ∨ v 34 ∨ v 8 ∨ ¬ v 13 ∨ v 7 ∨ ¬ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b55 : v 55 := u5x3 h.g43.c5997 b31 b132 b168 b240
  exact u4x4 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50) (neg2 b55)

theorem d21787 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 80 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b3 : v 3 := u6x0 (d21778 v h) b80 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b10 : ¬ v 10 := u12x0 (d21785 v h) (neg2 b158) b34 (neg2 b3) b67 (neg2 b111) (neg2 b13) b80 (neg2 b70) b132 b41 (neg2 b17)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b261 : v 261 := u11x0 (d21786 v h) b31 b10 b275 (neg2 b158) b34 b8 (neg2 b13) b7 (neg2 b2) b26
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u7x7 (d16240 v h) b72 b69 b71 b34 b26 (neg2 b25) (neg2 b33)

theorem d21790 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 77 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d21793 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 229 ∨ v 193 ∨ ¬ v 30 ∨ ¬ v 121 ∨ v 158 ∨ ¬ v 3 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b77 : v 77 := u5x1 (d21790 v h) (neg2 b42) b80 (neg2 b2) (neg2 b20)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b31 : v 31 := u5x0 h.g43.c6009 b132 b47 b204 b240
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u5x5 h.g43.c5901 b14 b39 b47 b194 b230

theorem d21794 (v : Nat → Prop) (h : Inputs v) : v 270 ∨ v 29 ∨ ¬ v 261 ∨ ¬ v 79 ∨ v 23 ∨ v 21 ∨ v 7 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b270 : ¬ v 270 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b342 : ¬ v 342 := u2x0 h.g52.c7100 b180
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u6x6 (d17031 v h) (neg2 b244) b29 (neg2 b79) b341 b342 b343

theorem d21795 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 30 ∨ ¬ v 88 ∨ v 158 ∨ v 34 ∨ ¬ v 3 ∨ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  exact u11x11 (d21793 v h) (neg2 b88) b229 b193 (neg2 b30) (neg2 b121) b158 (neg2 b3) b80 (neg2 b70) (neg2 b2) (neg2 b17)

theorem d21796 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 158 ∨ v 34 ∨ ¬ v 3 ∨ v 80 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b270 : v 270 := u8x0 (d21794 v h) b29 (neg2 b261) (neg2 b79) b23 b21 b7 (neg2 b17)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b167 : v 167 := u5x2 (d17176 v h) b85 (neg2 b168) b165 b166
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b72 : ¬ v 72 := u3x1 h.g26.c3550 (neg2 b167) b8
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b121 : ¬ v 121 := u10x0 (d21795 v h) (neg2 b30) (neg2 b88) b158 b34 (neg2 b3) b80 (neg2 b70) (neg2 b2) (neg2 b17)
  have b118 : v 118 := u6x5 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b69 : ¬ v 69 := u3x1 h.g23.c3228 (neg2 b118) b4
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u7x7 (d16240 v h) b72 b69 b71 b34 b26 (neg2 b25) (neg2 b33)

theorem d21797 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ ¬ v 121 ∨ v 31 ∨ ¬ v 29 ∨ v 272 ∨ ¬ v 122 ∨ v 201 ∨ ¬ v 3 ∨ v 202 ∨ ¬ v 13 ∨ v 21 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : ¬ v 168 := fun z => rejected (Or.inl z)
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b172 : ¬ v 172 := u6x2 (d15085 v h) (neg2 b29) (neg2 b271) (neg2 b3) (neg2 b25) (neg2 b17)
  have b203 : v 203 := u5x1 (d17233 v h) b7 b201 (neg2 b204) b202
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b50 : v 50 := u3x2 h.g23.c3256 (neg2 b121) (neg2 b92)
  have b55 : v 55 := u5x3 h.g43.c5997 b31 b132 b168 b240
  exact u4x4 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50) (neg2 b55)

theorem d21798 (v : Nat → Prop) (h : Inputs v) : v 118 ∨ v 158 ∨ v 34 ∨ ¬ v 3 ∨ v 80 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : ¬ v 118 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b29 : v 29 := u10x0 (d21796 v h) b158 b34 (neg2 b3) b80 b21 (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b168 : v 168 := u13x0 (d21797 v h) (neg2 b121) b31 (neg2 b29) b272 (neg2 b122) b201 (neg2 b3) b202 (neg2 b13) b21 (neg2 b2) (neg2 b17)
  have b167 : v 167 := u5x2 (d17176 v h) b85 (neg2 b168) b165 b166
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b30 : ¬ v 30 := u10x1 (d21795 v h) (neg2 b121) (neg2 b88) b158 b34 (neg2 b3) b80 (neg2 b70) (neg2 b2) (neg2 b17)
  have b77 : v 77 := u5x1 (d21790 v h) (neg2 b42) b80 (neg2 b2) (neg2 b20)
  exact u5x5 h.g14.c1647 b26 (neg2 b77) b30 (neg2 b79) b72

theorem d21799 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 80 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : v 3 := u6x0 (d21778 v h) b80 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b158 : ¬ v 158 := u8x0 (d21787 v h) b34 b80 b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b29 : v 29 := u10x0 (d21796 v h) b158 b34 (neg2 b3) b80 b21 (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b118 : v 118 := u10x0 (d21798 v h) b158 b34 (neg2 b3) b80 b21 (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u5x5 h.g17.c2038 b36 (neg2 b81) b78 b39 b80

theorem d21800 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 30 ∨ v 147 ∨ v 115 ∨ ¬ v 37 ∨ ¬ v 77 ∨ ¬ v 34 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 67 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b147 : ¬ v 147 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b27 : ¬ v 27 := u15x0 (d21647 v h) (neg2 b88) b230 b194 b226 b190 (neg2 b30) b42 b118 (neg2 b70) b192 b120 b228 b4 (neg2 b3)
  have b29 : ¬ v 29 := u6x1 (d21619 v h) (neg2 b30) b194 b230 b122 (neg2 b3)
  have b16 : v 16 := u9x0 (d21646 v h) (neg2 b46) b122 b230 b194 (neg2 b77) (neg2 b30) (neg2 b70) (neg2 b79)
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b184 : ¬ v 184 := u5x2 (d17214 v h) (neg2 b77) b32 b182 b183
  have b74 : v 74 := u5x2 h.g15.c1739 b27 b29 (neg2 b79) b32
  have b146 : ¬ v 146 := u3x0 h.g25.c3411 (neg2 b74) b24
  have b148 : v 148 := u10x1 (d21640 v h) (neg2 b74) b24 b32 b184 (neg2 b77) (neg2 b70) (neg2 b79) (neg2 b3) (neg2 b17)
  exact u4x4 (d17152 v h) b81 (neg2 b148) b147 b146

theorem d21801 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b3 : v 3 := u6x0 (d21778 v h) b80 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b34 : v 34 := u7x0 (d21799 v h) b80 b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b77 : v 77 := u6x5 (d20804 v h) (neg2 b34) (neg2 b20) b80 b78 (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b37 : v 37 := u5x1 h.g17.c2065 b36 b78 b39 b80
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b88 : ¬ v 88 := u13x0 (d21800 v h) (neg2 b30) b147 b115 (neg2 b37) (neg2 b77) (neg2 b34) (neg2 b3) (neg2 b79) b67 (neg2 b70) b41 (neg2 b17)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b158 : ¬ v 158 := u6x4 (d16889 v h) b4 (neg2 b70) b157 b156 b154
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b29 : v 29 := u8x1 (d21794 v h) b270 (neg2 b261) (neg2 b79) b23 b21 b7 (neg2 b17)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b31 : v 31 := u13x2 (d21797 v h) b168 (neg2 b121) (neg2 b29) b272 (neg2 b122) b201 (neg2 b3) b202 (neg2 b13) b21 (neg2 b2) (neg2 b17)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d21802 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 34 ∨ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  exact u6x6 (d21466 v h) b71 b72 (neg2 b80) b34 b3 (neg2 b17)

theorem d21803 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 4 ∨ v 34 ∨ v 3 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u3x1 (d20416 v h) (neg2 b4) (neg2 b20)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b16 : ¬ v 16 := u4x3 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b4)
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b285 : v 285 := u6x0 (d21776 v h) (neg2 b77) b34 b3 b41 (neg2 b17)
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b136 : v 136 := u2x1 h.g47.c6628 (neg2 b285)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d21804 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : v 4 := u7x0 (d21802 v h) b34 b3 (neg2 b80) (neg2 b70) b41 (neg2 b17)
  have b8 : ¬ v 8 := u3x1 (d20416 v h) (neg2 b4) (neg2 b20)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b79 : v 79 := u7x0 (d21803 v h) (neg2 b4) b34 b3 (neg2 b2) b41 (neg2 b17)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21805 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u7x0 (d21804 v h) b3 (neg2 b80) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b189 : v 189 := u5x4 (d20912 v h) (neg2 b20) (neg2 b34) b153 (neg2 b2)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  exact u5x5 h.g36.c4538 b26 b132 (neg2 b158) b204 (neg2 b230)

theorem d21806 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 116 ∨ ¬ v 156 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 70 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b58 : v 58 := u5x0 (d13143 v h) b93 b96 (neg2 b156) b101
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  have b64 : ¬ v 64 := u4x3 h.g2.c181 (neg2 b2) (neg2 b15) (neg2 b58)
  exact u5x5 h.g21.c2982 b60 b77 b78 b79 b64

theorem d21807 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 266 ∨ v 274 ∨ v 35 ∨ v 81 ∨ v 168 ∨ v 125 ∨ v 124 ∨ ¬ v 80 ∨ v 21 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b267 : ¬ v 267 := u7x0 (d21135 v h) b35 b168 b7 b274 b27 b21
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u5x5 (d17113 v h) b81 (neg2 b127) b124 b125 b126

theorem d21808 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21801 v h) b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b3 : v 3 := u6x0 (d21805 v h) (neg2 b80) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b36 : v 36 := u3x2 h.g22.c3188 (neg2 b112) (neg2 b84)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b77 : v 77 := u8x0 (d21806 v h) (neg2 b116) (neg2 b156) b79 (neg2 b3) (neg2 b70) (neg2 b2) (neg2 b17)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b44 : v 44 := u12x1 (d20099 v h) (neg2 b87) (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b35 : ¬ v 35 := u4x0 h.g7.c630 (neg2 b36) (neg2 b43) (neg2 b44)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b27 : v 27 := u11x0 (d21807 v h) b266 b274 b35 b81 b168 b125 b124 (neg2 b80) b21 b7
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u8x8 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b43) (neg2 b27) (neg2 b25) (neg2 b3)

theorem d21809 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 29 ∨ v 228 ∨ v 192 ∨ v 158 ∨ v 124 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b49 : ¬ v 49 := u7x0 (d19312 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u6x0 (d20046 v h) (neg2 b163) (neg2 b120) b162 b85 b101
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g18.c2332 b44 b77 b78 b79 b48

theorem d21810 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 228 ∨ v 192 ∨ v 158 ∨ v 124 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b77 : v 77 := u13x0 (d21809 v h) (neg2 b29) b228 b192 b158 b124 b79 (neg2 b3) (neg2 b80) (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  exact u4x4 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37) (neg2 b38)

theorem d21811 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 10 ∨ v 136 ∨ v 171 ∨ v 207 ∨ v 243 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 228 ∨ v 192 ∨ v 158 ∨ v 242 ∨ v 206 ∨ v 170 ∨ ¬ v 75 ∨ v 68 ∨ ¬ v 15 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b49 : ¬ v 49 := u7x0 (d19312 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b16 : v 16 := u5x4 h.g11.c1212 b8 b77 b12 b79
  have b33 : ¬ v 33 := u8x6 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b3)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b9 : ¬ v 9 := u4x0 h.g0.c25 (neg2 b15) (neg2 b10) (neg2 b16)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b66 : ¬ v 66 := u9x8 (d21379 v h) b9 b136 b171 b207 b243 b206 b242 b170
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b163 : ¬ v 163 := u5x1 (d17169 v h) b85 b161 b162 b160
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d21812 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 12 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 228 ∨ v 192 ∨ ¬ v 120 ∨ v 158 ∨ ¬ v 75 ∨ v 124 ∨ v 101 ∨ ¬ v 15 ∨ v 8 ∨ v 4 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x0 h.g6.c520 (neg2 b30) (neg2 b35) (neg2 b38)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u6x0 (d20046 v h) (neg2 b163) (neg2 b120) b162 b85 b101
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b199 : v 199 := u5x3 h.g44.c6253 b24 b127 b48 b235
  exact u3x3 h.g45.c6515 (neg2 b271) (neg2 b199) b27

theorem d21813 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 136 ∨ ¬ v 17 ∨ v 171 ∨ v 207 ∨ v 243 ∨ ¬ v 30 ∨ ¬ v 35 ∨ v 228 ∨ v 192 ∨ v 158 ∨ v 242 ∨ v 206 ∨ v 170 ∨ ¬ v 75 ∨ v 68 ∨ ¬ v 15 ∨ v 79 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b10 : ¬ v 10 := u23x1 (d21811 v h) b77 b136 b171 b207 b243 (neg2 b30) (neg2 b35) b228 b192 b158 b242 b206 b170 (neg2 b75) b68 (neg2 b15) b79 (neg2 b3) (neg2 b80) (neg2 b70) b85 (neg2 b17)
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21814 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b80 : v 80 := u6x0 (d21801 v h) b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b3 : v 3 := u6x0 (d21805 v h) (neg2 b80) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b72 : ¬ v 72 := u3x1 h.g22.c3186 (neg2 b112) b8
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b158 : ¬ v 158 := u7x0 (d21808 v h) b34 b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b29 : ¬ v 29 := u12x0 (d21810 v h) b228 b192 b158 b124 b79 (neg2 b3) (neg2 b80) (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b77 : ¬ v 77 := u19x0 (d21812 v h) b12 (neg2 b30) (neg2 b35) b228 b192 (neg2 b120) b158 (neg2 b75) b124 b101 (neg2 b15) b8 b4 (neg2 b80) (neg2 b70) (neg2 b2) b85 (neg2 b17)
  exact u22x22 (d21813 v h) b77 b136 (neg2 b17) b171 b207 b243 (neg2 b30) (neg2 b35) b228 b192 b158 b242 b206 b170 (neg2 b75) b68 (neg2 b15) b79 (neg2 b3) (neg2 b80) (neg2 b70) b85

theorem d21815 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 116 ∨ v 68 ∨ ¬ v 107 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 24 ∨ v 40 ∨ v 118 ∨ ¬ v 3 ∨ ¬ v 80 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b44 : v 44 := u12x1 (d20099 v h) (neg2 b87) (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b35 : ¬ v 35 := u4x0 h.g7.c631 (neg2 b37) (neg2 b43) (neg2 b45)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b27 : ¬ v 27 := u8x5 (d18492 v h) (neg2 b30) b230 b194 b122 (neg2 b43) (neg2 b25) (neg2 b3)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  exact u5x5 h.g44.c6289 b24 b40 b163 b199 b235

theorem d21816 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u6x0 (d21801 v h) b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b3 : v 3 := u6x0 (d21805 v h) (neg2 b80) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b34 : v 34 := u6x0 (d21814 v h) b21 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b40 : ¬ v 40 := u6x1 (d20590 v h) (neg2 b2) (neg2 b34) (neg2 b20) b79 b78
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b24 : ¬ v 24 := u3x1 (d20393 v h) (neg2 b2) (neg2 b15)
  have b37 : v 37 := u5x1 h.g17.c2061 b36 b78 b79 b40
  have b77 : v 77 := u5x1 h.g16.c2007 b36 b78 b79 b40
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b84 : ¬ v 84 := u3x1 h.g22.c3188 (neg2 b112) b36
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b158 : ¬ v 158 := u14x0 (d21815 v h) b116 b68 (neg2 b107) (neg2 b77) (neg2 b37) b24 b40 b118 (neg2 b3) (neg2 b80) (neg2 b70) b41 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g36.c4555 b26 (neg2 b122) b168 b204 b240

theorem d21817 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 2 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b80 : v 80 := u6x1 (d21778 v h) b3 (neg2 b70) (neg2 b2) b41 (neg2 b17)
  exact u6x6 (d21805 v h) b3 (neg2 b80) (neg2 b70) (neg2 b2) b41 (neg2 b17)

theorem d21818 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 158 ∨ v 34 ∨ v 31 ∨ ¬ v 13 ∨ v 10 ∨ v 8 ∨ v 29 ∨ ¬ v 21 ∨ v 7 ∨ ¬ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b275 : v 275 := u11x3 (d21786 v h) b261 b31 b10 (neg2 b158) b34 b8 (neg2 b13) b7 (neg2 b2) b26
  have b204 : v 204 := u7x2 (d20461 v h) b168 b29 (neg2 b158) b26 b132 (neg2 b21)
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d21820 (v : Nat → Prop) (h : Inputs v) : v 118 ∨ v 42 ∨ ¬ v 261 ∨ v 170 ∨ v 166 ∨ v 120 ∨ v 156 ∨ v 71 ∨ ¬ v 14 ∨ ¬ v 13 ∨ v 10 ∨ ¬ v 3 ∨ v 136 ∨ v 29 ∨ ¬ v 70 ∨ v 7 ∨ v 154 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : ¬ v 118 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b30 : v 30 := u5x2 h.g14.c1671 b26 b29 b71 b72
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b176 : ¬ v 176 := u5x1 (d14529 v h) b12 b22 (neg2 b13) (neg2 b14)
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b172 : ¬ v 172 := u5x3 (d17185 v h) b10 (neg2 b70) b171 b170
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b308 : v 308 := u5x1 (d16964 v h) b176 b305 b307 (neg2 b70)
  exact u3x3 h.g48.c6823 (neg2 b308) (neg2 b244) b10

theorem d21821 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 14 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  exact u5x5 h.g17.c2038 b36 (neg2 b81) b78 b39 b80

theorem d21822 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 80 ∨ ¬ v 21 ∨ ¬ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  exact u5x5 h.g18.c2390 b44 b45 b78 b47 b80

theorem d21823 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u5x0 (d21816 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b3 : v 3 := u5x0 (d21817 v h) (neg2 b70) (neg2 b17) (neg2 b2) b41
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21625 v h) (neg2 b2) b80 (neg2 b21) b26
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b81 : ¬ v 81 := u5x0 (d21821 v h) (neg2 b14) b80 (neg2 b3) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : ¬ v 42 := u5x0 (d21822 v h) b80 (neg2 b21) (neg2 b2) (neg2 b20)
  have b261 : ¬ v 261 := u18x2 (d21820 v h) b118 b42 b170 b166 b120 b156 b71 (neg2 b14) (neg2 b13) b10 (neg2 b3) b136 b29 (neg2 b70) b7 b154 (neg2 b17)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b34 : v 34 := u12x2 (d21818 v h) b261 (neg2 b158) b31 (neg2 b13) b10 b8 b29 (neg2 b21) b7 (neg2 b2) b26
  have b204 : v 204 := u7x2 (d20461 v h) b168 b29 (neg2 b158) b26 b132 (neg2 b21)
  have b68 : ¬ v 68 := u7x0 (d21631 v h) b172 (neg2 b70) b206 b242 b9 b10
  have b77 : v 77 := u6x5 (d20804 v h) (neg2 b34) (neg2 b20) b80 b78 (neg2 b2)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b153 : ¬ v 153 := u13x4 (d21650 v h) (neg2 b77) b42 b68 b286 (neg2 b34) (neg2 b70) (neg2 b2) b41 b80 (neg2 b21) (neg2 b3) (neg2 b17)
  exact u4x4 (d19566 v h) b7 b36 (neg2 b204) b153

theorem d21824 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 115 ∨ ¬ v 156 ∨ ¬ v 158 ∨ v 207 ∨ v 243 ∨ v 131 ∨ v 203 ∨ v 239 ∨ v 121 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b45 : v 45 := u11x4 (d21670 v h) (neg2 b156) b118 b82 b34 (neg2 b70) b136 b207 b243 b121 b10
  have b77 : v 77 := u8x0 (d21806 v h) (neg2 b116) (neg2 b156) b79 (neg2 b3) (neg2 b70) (neg2 b2) (neg2 b17)
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  exact u12x12 (d20099 v h) (neg2 b87) b44 (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26

theorem d21825 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u5x0 (d21816 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b80 : v 80 := u5x0 (d21823 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b3 : v 3 := u5x0 (d21817 v h) (neg2 b70) (neg2 b17) (neg2 b2) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b34 : v 34 := u15x0 (d21824 v h) b115 (neg2 b156) (neg2 b158) b207 b243 b131 b203 b239 b121 (neg2 b3) (neg2 b21) (neg2 b70) (neg2 b2) (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b40 : ¬ v 40 := u6x1 (d20590 v h) (neg2 b2) (neg2 b34) (neg2 b20) b79 b78
  exact u5x5 h.g17.c2061 b36 b37 b78 b79 b40

theorem d21826 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ ¬ v 80 ∨ ¬ v 3 ∨ ¬ v 21 ∨ ¬ v 70 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b79 : ¬ v 79 := u8x2 (d21574 v h) (neg2 b70) (neg2 b80) b34 b154 b4 (neg2 b3) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b118 : ¬ v 118 := u8x0 (d19958 v h) b79 (neg2 b75) b78 b26 (neg2 b17) (neg2 b3) (neg2 b70)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b77 : ¬ v 77 := u19x0 (d21812 v h) b12 (neg2 b30) (neg2 b35) b228 b192 (neg2 b120) b158 (neg2 b75) b124 b101 (neg2 b15) b8 b4 (neg2 b80) (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b49 : ¬ v 49 := u7x0 (d19312 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b57 : ¬ v 57 := u7x0 (d19310 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  exact u4x4 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36) (neg2 b37)

theorem d21827 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b21 : v 21 := u5x0 (d21816 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b3 : v 3 := u5x0 (d21817 v h) (neg2 b70) (neg2 b17) (neg2 b2) b41
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b80 : v 80 := u5x0 (d21823 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b158 : ¬ v 158 := u5x0 (d21825 v h) (neg2 b70) (neg2 b2) b41 (neg2 b17)
  have b34 : v 34 := u9x0 (d21826 v h) b158 (neg2 b80) (neg2 b3) (neg2 b21) (neg2 b70) (neg2 b2) b85 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b40 : ¬ v 40 := u6x1 (d20590 v h) (neg2 b2) (neg2 b34) (neg2 b20) b79 b78
  exact u5x5 h.g17.c2061 b36 b37 b78 b79 b40

theorem d21828 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 80 ∨ v 77 ∨ ¬ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d21829 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 77 ∨ ¬ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b34 : ¬ v 34 := u6x0 (d20804 v h) (neg2 b20) b80 b78 (neg2 b2) b77
  have b42 : ¬ v 42 := u5x0 (d21790 v h) b77 b80 (neg2 b2) (neg2 b20)
  have b50 : ¬ v 50 := u5x0 (d21828 v h) b80 b77 (neg2 b2) (neg2 b20)
  have b58 : v 58 := u5x4 h.g36.c4608 b26 b34 b42 b50
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g21.c2986 b60 b77 b78 b63 b80

theorem d21830 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 79 ∨ ¬ v 106 ∨ v 118 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 154 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b82 : ¬ v 82 := u6x0 (d16888 v h) b34 b157 b156 (neg2 b158) b154
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b204 : v 204 := u5x3 h.g36.c4591 b26 b34 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g36.c4594 b26 b34 (neg2 b158) b240
  have b201 : v 201 := u6x3 (d17237 v h) b8 (neg2 b69) b203 (neg2 b204) b202
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b90 : v 90 := u2x1 h.g29.c3764 (neg2 b201)
  have b44 : v 44 := u3x2 h.g29.c3770 (neg2 b201) (neg2 b86)
  have b27 : ¬ v 27 := u4x0 h.g6.c547 (neg2 b29) (neg2 b43) (neg2 b45)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b5 : v 5 := u5x2 (d18143 v h) (neg2 b80) (neg2 b79) b27 b19
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21831 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 80 ∨ ¬ v 79 ∨ v 190 ∨ ¬ v 106 ∨ v 226 ∨ v 118 ∨ ¬ v 69 ∨ ¬ v 2 ∨ v 85 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b158 : ¬ v 158 := u11x0 (d21830 v h) b34 (neg2 b29) (neg2 b80) (neg2 b79) (neg2 b106) b118 (neg2 b69) (neg2 b2) b154 (neg2 b17)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b230 : ¬ v 230 := u6x3 (d16902 v h) (neg2 b82) b34 b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16895 v h) (neg2 b82) b34 b190 b192 b193
  have b35 : v 35 := u3x2 h.g22.c3139 (neg2 b106) (neg2 b82)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  exact u6x6 (d20767 v h) b27 (neg2 b163) b160 (neg2 b79) (neg2 b80) b85

theorem d21832 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 34 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  exact u3x3 (d20431 v h) (neg2 b34) (neg2 b19) b5

theorem d21833 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 19 ∨ v 125 ∨ v 115 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 80 ∨ v 67 ∨ ¬ v 79 ∨ ¬ v 106 ∨ ¬ v 69 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  have b116 : v 116 := u4x0 (d17108 v h) b115 b41 (neg2 b86)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b27 : ¬ v 27 := u4x0 h.g6.c547 (neg2 b29) (neg2 b43) (neg2 b45)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b235 : v 235 := u11x1 (d15836 v h) b19 b126 b162 b198 (neg2 b74) (neg2 b69) b125 b197 b161 b6
  exact u5x5 (d17274 v h) b6 (neg2 b69) (neg2 b235) b233 b234

theorem d21834 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b70 : ¬ v 70 := u4x0 (d21827 v h) (neg2 b2) b41 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b80 : v 80 := u4x0 (d21829 v h) b77 (neg2 b2) (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  have b34 : v 34 := u13x0 (d21831 v h) b6 (neg2 b29) (neg2 b80) (neg2 b79) b190 (neg2 b106) b226 b118 (neg2 b69) (neg2 b2) b85 (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b19 : ¬ v 19 := u3x0 (d21832 v h) (neg2 b34) (neg2 b2)
  have b86 : ¬ v 86 := u12x0 (d21833 v h) b19 b125 b115 b6 (neg2 b29) (neg2 b80) b67 (neg2 b79) (neg2 b106) (neg2 b69) b41
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b168 : ¬ v 168 := u6x2 (d17181 v h) b8 (neg2 b69) b167 b165 b166
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b201 : ¬ v 201 := u3x0 h.g29.c3769 (neg2 b82) b36
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d21835 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 37 ∨ v 374 ∨ v 81 ∨ ¬ v 7 ∨ ¬ v 10 ∨ ¬ v 44 ∨ v 230 ∨ v 349 ∨ v 275 ∨ v 82 ∨ v 194 ∨ v 34 ∨ v 274 ∨ v 122 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b252 : v 252 := u4x0 (d17041 v h) (neg2 b87) b348 b349
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b13 : v 13 := u4x3 (d16912 v h) b274 b275 (neg2 b252)
  have b39 : v 39 := u5x1 (d17088 v h) (neg2 b252) (neg2 b84) b374 b373
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  have b14 : ¬ v 14 := u4x1 h.g3.c276 (neg2 b10) (neg2 b37) (neg2 b39)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d21836 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 346 ∨ v 374 ∨ v 81 ∨ ¬ v 7 ∨ ¬ v 53 ∨ ¬ v 10 ∨ ¬ v 44 ∨ v 4 ∨ v 230 ∨ v 349 ∨ v 377 ∨ v 275 ∨ v 82 ∨ v 194 ∨ v 34 ∨ ¬ v 70 ∨ v 274 ∨ v 122 ∨ v 154 ∨ v 376 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b156 : ¬ v 156 := u16x0 (d21835 v h) (neg2 b37) b374 b81 (neg2 b7) (neg2 b10) (neg2 b44) b230 b349 b275 b82 b194 b34 b274 b122 b348
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b40 : v 40 := u5x1 (d17037 v h) (neg2 b256) (neg2 b83) b346 b345
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  have b16 : ¬ v 16 := u4x1 h.g3.c277 (neg2 b10) (neg2 b37) (neg2 b40)
  have b56 : ¬ v 56 := u4x3 h.g7.c669 (neg2 b37) (neg2 b40) (neg2 b53)
  exact u5x5 h.g44.c6178 b16 b122 b48 b56 b230

theorem d21837 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 34 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : v 3 := u4x3 (d20497 v h) (neg2 b189) b2 b41
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b44 : v 44 := u5x2 h.g38.c4959 b8 b122 b52 b230
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : ¬ v 33 := u6x4 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b3)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b53 : v 53 := u5x1 h.g20.c2709 b52 b78 b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b37 : ¬ v 37 := u22x0 (d21836 v h) b346 b374 b81 (neg2 b7) (neg2 b53) (neg2 b10) (neg2 b44) b4 b230 b349 b377 b275 b82 b194 b34 (neg2 b70) b274 b122 b154 b376 b348
  have b83 : ¬ v 83 := u5x2 (d17036 v h) (neg2 b244) b37 b346 b345
  have b84 : ¬ v 84 := u5x2 (d17085 v h) (neg2 b244) b37 b374 b373
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d21838 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 255 ∨ ¬ v 16 ∨ ¬ v 90 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 256 ∨ v 68 ∨ v 49 ∨ ¬ v 3 ∨ v 80 ∨ v 66 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b77 : v 77 := u10x3 (d21779 v h) b66 b68 b49 (neg2 b83) (neg2 b10) (neg2 b3) b67 b80 (neg2 b17)
  have b56 : ¬ v 56 := u4x3 h.g4.c333 (neg2 b10) (neg2 b16) (neg2 b53)
  have b254 : v 254 := u5x3 (d17318 v h) (neg2 b77) b32 (neg2 b256) b255
  exact u3x3 h.g33.c4111 (neg2 b254) (neg2 b90) b56

theorem d21839 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 90 ∨ v 67 ∨ ¬ v 83 ∨ ¬ v 15 ∨ ¬ v 256 ∨ v 68 ∨ ¬ v 79 ∨ ¬ v 44 ∨ v 230 ∨ v 49 ∨ ¬ v 3 ∨ v 194 ∨ v 80 ∨ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b256 : v 256 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b32 : ¬ v 32 := u4x3 h.g2.c231 (neg2 b3) (neg2 b16) (neg2 b25)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b10 : ¬ v 10 := u13x0 (d21838 v h) b255 (neg2 b16) (neg2 b90) b67 (neg2 b83) (neg2 b256) b68 b49 (neg2 b3) b80 b66 (neg2 b17)
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b12 : ¬ v 12 := u4x2 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b16)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21840 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b3 : v 3 := u4x3 (d20497 v h) (neg2 b189) b2 b41
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : v 44 := u5x2 h.g38.c4959 b8 b122 b52 b230
  have b79 : v 79 := u5x0 (d21837 v h) b34 b80 b41 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b187 : ¬ v 187 := u2x0 h.g28.c3673 b91
  have b90 : v 90 := u4x0 (d17216 v h) b188 b187 (neg2 b189)
  have b7 : ¬ v 7 := u16x0 (d21839 v h) (neg2 b90) b67 (neg2 b83) (neg2 b15) (neg2 b256) b68 (neg2 b79) (neg2 b44) b230 b49 (neg2 b3) b194 b80 b2 (neg2 b17)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x1 h.g7.c635 (neg2 b36) (neg2 b44) (neg2 b45)
  exact u5x5 h.g15.c1819 b33 b37 b66 (neg2 b83) b68

theorem d21842 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 72 ∨ v 3 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b49 : ¬ v 49 := u6x0 (d21513 v h) b72 (neg2 b30) b71 b69 (neg2 b17)
  have b57 : ¬ v 57 := u3x1 (d20381 v h) (neg2 b58) (neg2 b17)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d21843 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 3 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b71 : v 71 := u5x0 (d21842 v h) b72 b3 b41 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  exact u3x3 h.g23.c3222 (neg2 b116) (neg2 b88) b41

theorem d21844 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b4 : v 4 := u4x0 (d21843 v h) b3 b41 (neg2 b17)
  have b156 : ¬ v 156 := u8x0 (d19426 v h) b33 (neg2 b34) (neg2 b4) b2 b41 b3 (neg2 b70)
  have b157 : v 157 := u6x1 (d21472 v h) b156 (neg2 b34) b2 b3 (neg2 b17)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d21845 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 44 ∨ v 42 ∨ v 71 ∨ ¬ v 7 ∨ v 69 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d21846 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 132 ∨ v 295 ∨ ¬ v 44 ∨ ¬ v 45 ∨ v 379 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b49 : ¬ v 49 := u4x2 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g8.c719 (neg2 b44) (neg2 b45) (neg2 b53)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b240 : v 240 := u5x4 h.g36.c4552 b26 b132 b42 b50
  exact u8x8 (d9032 v h) (neg2 b158) (neg2 b240) b52 b379 b351 b323 b50 b295

theorem d21849 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 295 ∨ ¬ v 45 ∨ v 68 ∨ v 132 ∨ ¬ v 44 ∨ v 67 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u12x12 (d21846 v h) (neg2 b53) b132 b295 (neg2 b44) (neg2 b45) b379 (neg2 b10) (neg2 b37) (neg2 b3) (neg2 b34) (neg2 b158) b26

theorem d21850 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 79 ∨ ¬ v 3 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21851 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 132 ∨ ¬ v 44 ∨ ¬ v 156 ∨ v 49 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  exact u13x13 (d21849 v h) b49 b295 (neg2 b45) b68 b132 (neg2 b44) b67 (neg2 b10) (neg2 b37) (neg2 b3) (neg2 b34) b2 b26

theorem d21852 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 285 ∨ v 132 ∨ v 29 ∨ ¬ v 77 ∨ ¬ v 37 ∨ v 168 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u6x0 (d16933 v h) b28 (neg2 b77) b286 b285 b287
  have b53 : v 53 := u5x3 h.g41.c5348 b29 b132 b168 (neg2 b244)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21853 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 230 ∨ v 194 ∨ ¬ v 156 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b68 : v 68 := u12x0 (d21851 v h) b132 (neg2 b44) (neg2 b156) b49 (neg2 b10) (neg2 b37) (neg2 b3) (neg2 b34) b2 b41 b26
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b208 : v 208 := u10x0 (d21852 v h) b285 b132 b29 (neg2 b77) (neg2 b37) b168 (neg2 b34) b2 (neg2 b17)
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d21854 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 230 ∨ v 194 ∨ v 71 ∨ v 67 ∨ ¬ v 156 ∨ v 49 ∨ ¬ v 10 ∨ ¬ v 37 ∨ v 69 ∨ ¬ v 34 ∨ v 66 ∨ v 122 ∨ v 101 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c723 (neg2 b45) (neg2 b53) (neg2 b54)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21855 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 156 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 10 ∨ ¬ v 37 ∨ v 69 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b72 : v 72 := u7x0 (d21845 v h) (neg2 b44) b42 b71 (neg2 b7) b69 b2
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b132 : v 132 := u12x0 (d21853 v h) b230 b194 (neg2 b156) b49 (neg2 b7) (neg2 b77) (neg2 b10) (neg2 b37) (neg2 b34) b41 (neg2 b17)
  have b130 : v 130 := u5x2 (d17120 v h) b81 b131 b129 (neg2 b132)
  have b83 : v 83 := u2x1 h.g24.c3308 (neg2 b130)
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b68 : v 68 := u15x0 (d21854 v h) b230 b194 b71 b67 (neg2 b156) b49 (neg2 b10) (neg2 b37) b69 (neg2 b34) b66 b122 b101 b41
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  exact u5x5 h.g42.c5720 b30 b38 b168 b204 b240

theorem d21856 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 79 ∨ ¬ v 34 ∨ v 80 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21857 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 50 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 77 ∨ ¬ v 10 ∨ ¬ v 37 ∨ v 69 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b194 : v 194 := u12x1 (d21855 v h) b230 (neg2 b156) b49 (neg2 b7) (neg2 b77) (neg2 b10) (neg2 b37) b69 (neg2 b34) b41 (neg2 b17)
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b68 : ¬ v 68 := u3x1 h.g28.c3715 (neg2 b193) b2
  have b72 : ¬ v 72 := u3x1 h.g28.c3716 (neg2 b193) b4
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b46 : ¬ v 46 := u8x2 (d19362 v h) (neg2 b53) b72 (neg2 b45) (neg2 b37) (neg2 b34) b71 b69
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  exact u5x5 h.g17.c2189 b42 b69 b46 (neg2 b87) b72

theorem d21858 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 12 ∨ ¬ v 54 ∨ ¬ v 53 ∨ ¬ v 88 ∨ v 72 ∨ v 230 ∨ ¬ v 7 ∨ v 8 ∨ v 2 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b45 : ¬ v 45 := u4x0 h.g8.c723 (neg2 b46) (neg2 b53) (neg2 b54)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b67 : v 67 := u5x3 h.g17.c2142 b41 b45 b66 (neg2 b88)
  exact u4x4 (d7865 v h) b72 (neg2 b67) b11 b2

theorem d21859 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 53 ∨ ¬ v 45 ∨ ¬ v 34 ∨ v 69 ∨ ¬ v 37 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : ¬ v 46 := u8x2 (d19362 v h) (neg2 b53) b72 (neg2 b45) (neg2 b37) (neg2 b34) b71 b69
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d21860 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b34 : v 34 := u4x0 (d21840 v h) b80 b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b69 : ¬ v 69 := u5x1 h.g11.c1219 b8 b78 b79 b80
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b77 : v 77 := u5x1 h.g11.c1201 b8 (neg2 b70) b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b49 : ¬ v 49 := u5x0 (d21850 v h) b79 (neg2 b3) b80 (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b50 : ¬ v 50 := u5x0 (d21856 v h) b79 (neg2 b34) b80 (neg2 b20)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b156 : ¬ v 156 := u11x0 (d21857 v h) b50 b49 (neg2 b7) (neg2 b77) (neg2 b10) (neg2 b37) b69 (neg2 b34) b41 (neg2 b17)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b53 : v 53 := u5x1 h.g19.c2469 b49 b66 (neg2 b91) b68
  have b54 : v 54 := u5x2 h.g19.c2514 b50 b69 (neg2 b91) b72
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  have b194 : v 194 := u11x0 (d21858 v h) b12 (neg2 b54) (neg2 b53) (neg2 b88) b72 b230 (neg2 b7) b8 b2 b41
  have b192 : v 192 := u6x4 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b193
  have b67 : ¬ v 67 := u3x1 h.g28.c3707 (neg2 b192) b2
  have b71 : ¬ v 71 := u3x1 h.g28.c3708 (neg2 b192) b4
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  exact u7x7 (d21859 v h) b71 (neg2 b53) (neg2 b45) (neg2 b34) b69 (neg2 b37) b72

theorem d21861 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 49 ∨ ¬ v 46 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ ¬ v 10 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 8 ∨ ¬ v 34 ∨ v 112 ∨ v 2 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b67 : ¬ v 67 := u4x1 (d7865 v h) b72 b11 b2
  have b69 : ¬ v 69 := u5x1 (d12033 v h) b8 b112 b110 (neg2 b71)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b47 : ¬ v 47 := u12x4 (d21604 v h) b67 (neg2 b46) b49 b69 (neg2 b37) b68 (neg2 b88) b72 b41 (neg2 b34) b66
  have b54 : ¬ v 54 := u4x3 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b14 : v 14 := u5x0 h.g43.c5847 b122 b47 b194 b230
  have b55 : v 55 := u5x3 h.g19.c2517 b50 b69 b54 b72
  exact u4x4 h.g4.c332 (neg2 b10) (neg2 b14) (neg2 b53) (neg2 b55)

theorem d21862 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 46 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ ¬ v 10 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 112 ∨ v 2 ∨ v 41 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b11 : v 11 := u15x0 (d21861 v h) b49 (neg2 b46) b230 b194 (neg2 b37) (neg2 b10) b68 (neg2 b88) b72 b8 (neg2 b34) b112 b2 b41
  have b7 : ¬ v 7 := u4x0 h.g1.c132 (neg2 b11) (neg2 b44) (neg2 b46)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b45 : ¬ v 45 := u13x2 (d21849 v h) b49 b295 b68 b132 (neg2 b44) b67 (neg2 b10) (neg2 b37) (neg2 b3) (neg2 b34) b2 b26
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d21863 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 30 ∨ ¬ v 10 ∨ ¬ v 157 ∨ v 72 ∨ ¬ v 3 ∨ v 80 ∨ v 101 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b91 : ¬ v 91 := u5x3 h.g20.c2712 b52 b53 b78 b80
  have b71 : v 71 := u5x3 h.g19.c2565 b50 b53 b54 b72
  have b89 : v 89 := u4x0 h.g19.c2411 b90 b91 b92
  have b111 : ¬ v 111 := u3x0 h.g22.c3178 (neg2 b71) b8
  exact u5x5 (d17372 v h) (neg2 b89) b52 b110 b111 b112

theorem d21864 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 49 ∨ v 12 ∨ ¬ v 10 ∨ v 68 ∨ ¬ v 88 ∨ v 72 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 112 ∨ v 2 ∨ v 41 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u16x16 (d21862 v h) b49 (neg2 b46) b230 b194 (neg2 b37) (neg2 b10) b68 (neg2 b88) b72 b8 (neg2 b3) (neg2 b34) b112 b2 b41 b26

theorem d21865 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 37 ∨ ¬ v 10 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u4x0 (d21840 v h) b80 b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u4x0 (d21860 v h) b80 b41 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b49 : ¬ v 49 := u9x0 (d21863 v h) (neg2 b30) (neg2 b10) (neg2 b157) b72 (neg2 b3) b80 b101 (neg2 b17)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b230 : v 230 := u16x0 (d21864 v h) b194 (neg2 b37) b49 b12 (neg2 b10) b68 (neg2 b88) b72 b8 (neg2 b3) (neg2 b34) b112 b2 b41 b26
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b42 : v 42 := u3x2 h.g31.c3952 (neg2 b229) (neg2 b88)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  exact u5x5 h.g38.c4955 b8 b122 b44 b194 b60

theorem d21866 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 29 ∨ ¬ v 79 ∨ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b343 : ¬ v 343 := u3x0 h.g52.c7110 (neg2 b194) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b341 : v 341 := u6x3 (d17031 v h) (neg2 b244) b29 (neg2 b79) b342 b343
  have b132 : v 132 := u4x0 (d17377 v h) b271 b272 b270
  exact u3x3 h.g52.c7096 (neg2 b341) (neg2 b132) b28

theorem d21867 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 7 ∨ ¬ v 11 ∨ v 194 ∨ v 12 ∨ v 8 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d21868 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b34 : v 34 := u4x0 (d21840 v h) b80 b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u4x0 (d21860 v h) b80 b41 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1674 b26 b29 (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b194 : ¬ v 194 := u5x0 (d21866 v h) b29 (neg2 b79) b2 (neg2 b17)
  have b37 : ¬ v 37 := u6x1 (d21865 v h) b194 (neg2 b10) b80 b41 (neg2 b17)
  have b83 : ¬ v 83 := u5x3 h.g17.c2062 b36 b37 b78 b80
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b230 : v 230 := u7x0 (d21867 v h) (neg2 b7) (neg2 b11) b194 b12 b8 b122
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b331 : v 331 := u4x3 (d17386 v h) b2 (neg2 b230) (neg2 b67)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b42 : v 42 := u3x2 h.g31.c3952 (neg2 b229) (neg2 b88)
  have b216 : v 216 := u2x1 h.g51.c7009 (neg2 b331)
  have b9 : v 9 := u3x2 h.g51.c7014 (neg2 b331) (neg2 b208)
  have b61 : v 61 := u5x4 h.g41.c5400 b29 b37 b168 (neg2 b208)
  have b45 : v 45 := u10x1 (d19189 v h) b115 (neg2 b42) b33 b156 b116 b41 b37 (neg2 b34) b2
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b14 : ¬ v 14 := u4x3 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10)
  exact u7x7 (d14008 v h) (neg2 b9) b194 (neg2 b45) b14 (neg2 b13) (neg2 b61) b122

theorem d21869 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 49 ∨ v 42 ∨ ¬ v 45 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 71 ∨ ¬ v 14 ∨ v 116 ∨ ¬ v 88 ∨ ¬ v 79 ∨ v 8 ∨ v 4 ∨ ¬ v 3 ∨ v 81 ∨ v 36 ∨ v 80 ∨ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : v 12 := u7x4 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b8 b122
  have b69 : v 69 := u7x5 (d21845 v h) b72 (neg2 b44) b42 b71 (neg2 b7) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b13 : ¬ v 13 := u4x1 h.g0.c26 (neg2 b11) (neg2 b12) (neg2 b14)
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b77 : ¬ v 77 := u5x1 h.g14.c1647 b26 b30 (neg2 b79) b72
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b47 : ¬ v 47 := u4x3 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45)
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b216 : ¬ v 216 := u4x1 (d17256 v h) b89 b214 b215
  have b343 : v 343 := u6x5 (d17030 v h) (neg2 b248) b30 (neg2 b79) b341 b342
  exact u2x2 h.g52.c7108 (neg2 b343) b216

theorem d21870 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 42 ∨ ¬ v 45 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 71 ∨ ¬ v 14 ∨ v 116 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 79 ∨ v 8 ∨ v 4 ∨ ¬ v 3 ∨ v 81 ∨ v 36 ∨ ¬ v 34 ∨ v 80 ∨ v 2 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b7 : ¬ v 7 := u20x0 (d21869 v h) b49 b42 (neg2 b45) b230 b194 (neg2 b37) b71 (neg2 b14) b116 (neg2 b88) (neg2 b79) b8 b4 (neg2 b3) b81 b36 b80 b2 b26
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b50 : v 50 := u5x3 h.g36.c4552 b26 b132 b42 b240
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21871 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 71 ∨ ¬ v 14 ∨ ¬ v 157 ∨ v 72 ∨ ¬ v 79 ∨ ¬ v 3 ∨ v 80 ∨ v 101 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b77 : v 77 := u7x5 (d19306 v h) (neg2 b49) b80 b78 (neg2 b17) (neg2 b3) (neg2 b70)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b89 : ¬ v 89 := u5x1 h.g20.c2688 b52 b78 b55 b80
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b69 : v 69 := u6x4 (d21513 v h) (neg2 b49) b72 (neg2 b30) b71 (neg2 b17)
  have b111 : ¬ v 111 := u3x0 h.g22.c3182 (neg2 b91) b52
  exact u5x5 (d17373 v h) b8 (neg2 b69) b110 b111 b112

theorem d21872 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 49 ∨ v 10 ∨ v 116 ∨ v 68 ∨ ¬ v 88 ∨ ¬ v 79 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 80 ∨ v 2 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  exact u21x21 (d21870 v h) b49 b42 (neg2 b45) b230 b194 (neg2 b37) b71 (neg2 b14) b116 b68 (neg2 b88) (neg2 b79) b8 b4 (neg2 b3) b81 b36 (neg2 b34) b80 b2 b26

theorem d21873 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 37 ∨ v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : v 34 := u4x0 (d21840 v h) b80 b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b79 : v 79 := u4x0 (d21860 v h) b80 b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b10 : ¬ v 10 := u4x0 (d21868 v h) b80 b41 (neg2 b17)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b49 : ¬ v 49 := u10x0 (d21871 v h) b71 (neg2 b14) (neg2 b157) b72 (neg2 b79) (neg2 b3) b80 b101 (neg2 b17)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b230 : v 230 := u14x0 (d21872 v h) b194 (neg2 b37) b49 b10 b116 b68 (neg2 b88) (neg2 b79) (neg2 b3) (neg2 b34) b80 b2 (neg2 b17)
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b42 : v 42 := u3x2 h.g31.c3952 (neg2 b229) (neg2 b88)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  exact u5x5 h.g38.c4955 b8 b122 b44 b194 b60

theorem d21874 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 157 ∨ v 192 ∨ v 8 ∨ v 4 ∨ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b92 : v 92 := u2x1 h.g28.c3714 (neg2 b193)
  have b42 : v 42 := u3x2 h.g28.c3720 (neg2 b193) (neg2 b88)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  exact u5x5 h.g38.c4959 b8 b122 b44 b52 b230

theorem d21875 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 189 ∨ v 86 ∨ ¬ v 82 ∨ ¬ v 7 ∨ ¬ v 67 ∨ v 37 ∨ v 194 ∨ v 49 ∨ ¬ v 11 ∨ v 10 ∨ ¬ v 88 ∨ ¬ v 79 ∨ v 8 ∨ ¬ v 3 ∨ v 33 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b151 : ¬ v 151 := u2x0 (d16340 v h) (neg2 b67)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b12 : v 12 := u7x4 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b8 b122
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b153 : v 153 := u4x2 (d19537 v h) b37 b9 b189
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b317 : ¬ v 317 := u3x0 h.g49.c6894 (neg2 b153) b33
  have b152 : v 152 := u4x2 (d17160 v h) b86 (neg2 b153) b151
  have b212 : ¬ v 212 := u4x1 (d17248 v h) b89 b211 b210
  have b92 : ¬ v 92 := u3x1 h.g25.c3455 (neg2 b152) b49
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b207 : ¬ v 207 := u2x0 h.g29.c3805 b92
  have b244 : ¬ v 244 := u5x0 (d16987 v h) b37 b317 b318 (neg2 b82)
  have b208 : ¬ v 208 := u5x2 (d17244 v h) (neg2 b82) b37 b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21876 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b34 : v 34 := u4x0 (d21840 v h) b80 b41 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b79 : v 79 := u4x0 (d21860 v h) b80 b41 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b188 : ¬ v 188 := u3x0 h.g28.c3687 (neg2 b88) b41
  have b10 : ¬ v 10 := u4x0 (d21868 v h) b80 b41 (neg2 b17)
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b49 : ¬ v 49 := u10x0 (d21871 v h) b71 (neg2 b14) (neg2 b157) b72 (neg2 b79) (neg2 b3) b80 b101 (neg2 b17)
  have b194 : ¬ v 194 := u7x0 (d21874 v h) (neg2 b157) b192 b8 b4 b2 (neg2 b20)
  have b37 : ¬ v 37 := u5x1 (d21873 v h) b194 b80 b41 (neg2 b17)
  have b83 : ¬ v 83 := u5x3 h.g17.c2062 b36 b37 b78 b80
  have b39 : v 39 := u5x3 h.g17.c2065 b36 b37 b78 b80
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b189 : ¬ v 189 := u4x3 (d17216 v h) b90 b188 b187
  have b230 : v 230 := u17x0 (d21875 v h) b189 b86 (neg2 b82) (neg2 b7) (neg2 b67) b37 b194 b49 (neg2 b11) b10 (neg2 b88) (neg2 b79) b8 (neg2 b3) b33 b122
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b55 : ¬ v 55 := u4x3 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b50)
  have b42 : v 42 := u3x2 h.g31.c3952 (neg2 b229) (neg2 b88)
  have b53 : v 53 := u5x1 h.g19.c2472 b49 b66 b55 b68
  have b45 : v 45 := u10x1 (d19189 v h) b115 (neg2 b42) b33 b156 b116 b41 b37 (neg2 b34) b2
  exact u4x4 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50) (neg2 b53)

theorem d21877 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 84 ∨ ¬ v 45 ∨ v 71 ∨ v 79 ∨ ¬ v 44 ∨ v 8 ∨ v 230 ∨ ¬ v 3 ∨ v 194 ∨ v 34 ∨ ¬ v 80 ∨ v 122 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b112 : ¬ v 112 := u3x0 h.g22.c3188 (neg2 b84) b36
  have b77 : v 77 := u5x1 h.g16.c2006 b36 b78 b79 (neg2 b84)
  have b69 : ¬ v 69 := u5x1 (d17373 v h) b8 b110 b111 b112
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21878 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b194 : ¬ v 194 := u4x0 (d19501 v h) b34 b2 (neg2 b158)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b3 : v 3 := u4x3 (d20497 v h) (neg2 b189) b2 b41
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : v 44 := u5x2 h.g38.c4959 b8 b122 b52 b230
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b45 : v 45 := u5x1 (d17045 v h) (neg2 b244) (neg2 b87) b348 b349
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b37 : ¬ v 37 := u14x0 (d21877 v h) (neg2 b84) (neg2 b45) b71 b79 (neg2 b44) b8 b230 (neg2 b3) b194 b34 (neg2 b80) b122 b26
  have b36 : v 36 := u5x0 h.g17.c2060 b37 b78 b79 (neg2 b84)
  have b33 : v 33 := u5x0 h.g15.c1816 b37 b66 b67 b68
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d21879 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 68 ∨ v 12 ∨ ¬ v 10 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 71 ∨ ¬ v 156 ∨ v 79 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 34 ∨ v 2 ∨ v 41 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b132 : v 132 := u13x4 (d21849 v h) b49 b295 (neg2 b45) b68 (neg2 b44) b67 (neg2 b10) (neg2 b37) (neg2 b3) (neg2 b34) b2 b26
  have b69 : v 69 := u15x9 (d21854 v h) b68 b230 b194 b71 b67 (neg2 b156) b49 (neg2 b10) (neg2 b37) (neg2 b34) b66 b122 b101 b41
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b72 : ¬ v 72 := u5x4 h.g11.c1220 b8 (neg2 b69) b78 b79
  have b11 : ¬ v 11 := u7x2 (d21867 v h) b230 (neg2 b7) b194 b12 b8 b122
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d21880 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 10 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b92 : ¬ v 92 := u5x4 h.g20.c2710 b52 b53 b78 b79
  have b72 : v 72 := u5x4 h.g19.c2565 b50 b53 b54 b71
  have b89 : v 89 := u4x0 h.g19.c2411 b90 b91 b92
  have b112 : ¬ v 112 := u3x0 h.g22.c3186 (neg2 b72) b8
  exact u5x5 (d17372 v h) (neg2 b89) b52 b110 b111 b112

theorem d21881 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b49 : ¬ v 49 := u4x0 (d21880 v h) (neg2 b10) b41 (neg2 b17)
  have b68 : v 68 := u16x1 (d21879 v h) b49 b12 (neg2 b10) b230 b194 (neg2 b37) b71 (neg2 b156) b79 b8 (neg2 b3) (neg2 b34) b2 b41 b26
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b7 : ¬ v 7 := u7x1 (d21867 v h) b230 (neg2 b11) b194 b12 b8 b122
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  exact u3x3 h.g22.c3185 (neg2 b112) (neg2 b68) b7

theorem d21882 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 68 ∨ ¬ v 45 ∨ v 72 ∨ ¬ v 44 ∨ ¬ v 37 ∨ v 71 ∨ v 67 ∨ v 111 ∨ ¬ v 156 ∨ v 8 ∨ ¬ v 34 ∨ v 66 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g8.c719 (neg2 b44) (neg2 b45) (neg2 b53)
  have b69 : v 69 := u7x4 (d21859 v h) b71 (neg2 b53) (neg2 b45) (neg2 b34) (neg2 b37) b72
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b112 : v 112 := u5x4 (d17373 v h) b8 (neg2 b69) b110 b111
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  exact u3x3 h.g23.c3190 (neg2 b112) (neg2 b92) b52

theorem d21883 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 10 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b72 : ¬ v 72 := u5x4 h.g12.c1256 b8 b10 (neg2 b70) b79
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b50 : ¬ v 50 := u3x2 (d20383 v h) (neg2 b49) (neg2 b17)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b77 : v 77 := u7x6 (d19312 v h) (neg2 b49) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3)
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b30 : v 30 := u5x2 h.g14.c1645 b26 (neg2 b77) b71 (neg2 b80)
  have b89 : ¬ v 89 := u5x1 h.g20.c2684 b52 b78 b79 b56
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b69 : v 69 := u6x4 (d21513 v h) (neg2 b49) b72 (neg2 b30) b71 (neg2 b17)
  have b112 : ¬ v 112 := u3x0 h.g23.c3190 (neg2 b92) b52
  exact u5x5 (d17373 v h) b8 (neg2 b69) b110 b111 b112

theorem d21884 (v : Nat → Prop) (h : Inputs v) : v 112 ∨ v 72 ∨ v 42 ∨ ¬ v 44 ∨ v 71 ∨ v 111 ∨ v 8 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b112 : ¬ v 112 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b69 : ¬ v 69 := u5x1 (d17373 v h) b8 b110 b111 b112
  exact u7x7 (d21845 v h) b72 (neg2 b44) b42 b71 (neg2 b7) b69 b2

theorem d21885 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 37 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b10 : ¬ v 10 := u6x0 (d21881 v h) b230 b194 (neg2 b37) b41 (neg2 b17)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b72 : ¬ v 72 := u5x4 h.g12.c1256 b8 b10 (neg2 b70) b79
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b49 : ¬ v 49 := u4x0 (d21883 v h) b10 b41 (neg2 b17)
  have b68 : v 68 := u14x1 (d21882 v h) b49 (neg2 b45) b72 (neg2 b44) (neg2 b37) b71 b67 b111 (neg2 b156) b8 (neg2 b34) b66 b101
  have b112 : v 112 := u8x0 (d21884 v h) b72 b42 (neg2 b44) b71 b111 b8 b2
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b7 : v 7 := u3x2 h.g22.c3185 (neg2 b112) (neg2 b68)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d21886 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 37 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b230 : v 230 := u5x0 (d21885 v h) b194 (neg2 b37) b41 (neg2 b17)
  have b228 : v 228 := u6x4 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b229
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b42 : v 42 := u3x2 h.g31.c3944 (neg2 b228) (neg2 b87)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  exact u5x5 h.g38.c4955 b8 b122 b44 b194 b60

theorem d21887 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 156 ∨ v 8 ∨ v 4 ∨ v 193 ∨ v 2 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b192 : v 192 := u6x4 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b193
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b42 : v 42 := u3x2 h.g28.c3712 (neg2 b192) (neg2 b87)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  exact u5x5 h.g38.c4959 b8 b122 b44 b52 b230

theorem d21888 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 68 ∨ v 111 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr z))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  exact u3x3 h.g22.c3185 (neg2 b112) (neg2 b68) b7

theorem d21889 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b194 : ¬ v 194 := u7x0 (d21887 v h) (neg2 b156) b8 b4 b193 b2 (neg2 b20)
  have b37 : ¬ v 37 := u4x1 (d21886 v h) b194 b41 (neg2 b17)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b79 : ¬ v 79 := u7x4 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 b26 b154
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u3x0 (d21888 v h) (neg2 b68) b111
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b84 : ¬ v 84 := u5x4 h.g17.c2060 b36 b37 b78 b79
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b86 : ¬ v 86 := u4x3 (d17108 v h) b116 b115 b41
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b12 : v 12 := u7x4 (d21867 v h) b230 (neg2 b7) (neg2 b11) b194 b8 b122
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b77 : ¬ v 77 := u5x1 h.g14.c1645 b26 b30 b71 (neg2 b80)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b49 : ¬ v 49 := u7x0 (d19312 v h) b79 (neg2 b70) b78 (neg2 b17) (neg2 b3) b77
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b43 : v 43 := u5x3 (d18740 v h) (neg2 b156) b110 b26 b77
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b38 : ¬ v 38 := u4x2 h.g3.c279 (neg2 b12) (neg2 b16) (neg2 b40)
  have b19 : ¬ v 19 := u4x0 h.g5.c434 (neg2 b20) (neg2 b43) (neg2 b44)
  have b5 : ¬ v 5 := u4x0 h.g1.c126 (neg2 b7) (neg2 b43) (neg2 b44)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  exact u11x11 (d12851 v h) b5 b233 b196 b22 b197 b161 b198 b234 b162 b160 b38

theorem d21890 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b2 : ¬ v 2 := u3x0 (d21834 v h) b41 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b80 : v 80 := u3x0 (d21876 v h) b41 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b34 : v 34 := u3x0 (d21878 v h) b41 (neg2 b17)
  have b3 : v 3 := u4x0 (d21844 v h) (neg2 b34) b41 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b194 : ¬ v 194 := u7x0 (d21887 v h) (neg2 b156) b8 b4 b193 b2 (neg2 b20)
  have b230 : v 230 := u3x0 (d21889 v h) b41 (neg2 b17)
  have b228 : v 228 := u6x4 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b229
  have b95 : v 95 := u2x1 h.g31.c3938 (neg2 b228)
  have b42 : v 42 := u3x2 h.g31.c3944 (neg2 b228) (neg2 b87)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  exact u5x5 h.g38.c4955 b8 b122 b44 b194 b60

theorem d21891 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 68 ∨ v 91 ∨ v 90 ∨ v 50 ∨ ¬ v 45 ∨ ¬ v 37 ∨ v 230 ∨ v 194 ∨ v 66 ∨ v 67 ∨ ¬ v 10 ∨ v 71 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b38 : ¬ v 38 := u4x1 h.g7.c667 (neg2 b37) (neg2 b53) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c723 (neg2 b45) (neg2 b53) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  exact u5x5 h.g42.c5576 b12 b38 b46 b194 b230

theorem d21892 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 80 ∨ v 79 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  exact u5x5 h.g20.c2709 b52 b53 b78 b79 b80

theorem d21893 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 8 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b189 : ¬ v 189 := u4x2 (d19447 v h) (neg2 b72) b33 b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b7 : v 7 := u4x0 (d19563 v h) b36 b44 b189
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b2 : ¬ v 2 := u5x3 (d20912 v h) (neg2 b20) (neg2 b34) b153 b189
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b50 : ¬ v 50 := u5x0 (d21856 v h) b79 (neg2 b34) b80 (neg2 b20)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b49 : ¬ v 49 := u4x0 (d21892 v h) b80 b79 (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b68 : v 68 := u14x1 (d21891 v h) b49 b91 b90 b50 (neg2 b45) (neg2 b37) b230 b194 b66 b67 (neg2 b10) b71 b69
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b46 : ¬ v 46 := u4x1 h.g8.c723 (neg2 b45) (neg2 b53) (neg2 b54)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21894 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b189 : ¬ v 189 := u4x2 (d19447 v h) (neg2 b72) b33 b3
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b2 : ¬ v 2 := u5x3 (d20912 v h) (neg2 b20) (neg2 b34) b153 b189
  have b7 : v 7 := u4x0 (d19563 v h) b36 b44 b189
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b80 : v 80 := u4x0 (d21893 v h) (neg2 b8) (neg2 b156) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  exact u4x4 (d19571 v h) b11 b38 b46 b189

theorem d21895 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 194 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b8 : ¬ v 8 := u3x0 (d21894 v h) (neg2 b156) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b122 : v 122 := u5x1 h.g38.c4953 b8 b44 b194 b230
  have b36 : v 36 := u5x1 h.g39.c5007 b8 b44 b194 b230
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  exact u3x3 h.g23.c3254 (neg2 b121) (neg2 b80) b26

theorem d21896 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 230 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b3 : ¬ v 3 := u7x1 (d16043 v h) (neg2 b41) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b33 : ¬ v 33 := u7x0 (d15192 v h) b79 b78 b80 (neg2 b20) (neg2 b41) (neg2 b17)
  have b49 : ¬ v 49 := u4x0 (d21892 v h) b80 b79 (neg2 b17)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b2 : ¬ v 2 := u3x2 (d20413 v h) (neg2 b7) (neg2 b20)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : ¬ v 189 := u6x3 (d21503 v h) b33 b29 (neg2 b41) b3 (neg2 b17)
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  exact u5x5 (d21856 v h) (neg2 b50) b79 (neg2 b34) b80 (neg2 b20)

theorem d21897 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b8 : ¬ v 8 := u3x0 (d21894 v h) (neg2 b156) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : ¬ v 3 := u7x4 (d19171 v h) b78 b79 (neg2 b41) (neg2 b17) b77 (neg2 b70)
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b72 : ¬ v 72 := u5x4 h.g11.c1193 b8 b77 b78 b79
  have b48 : v 48 := u5x4 h.g18.c2332 b44 b77 b78 b79
  have b43 : v 43 := u5x3 (d18740 v h) (neg2 b156) b110 b26 b77
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b71 : v 71 := u7x0 (d19667 v h) b42 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b6 : ¬ v 6 := u4x0 h.g3.c298 (neg2 b16) (neg2 b43) (neg2 b48)
  exact u3x3 h.g22.c3145 (neg2 b107) (neg2 b71) b6

theorem d21898 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b8 : ¬ v 8 := u3x0 (d21894 v h) (neg2 b156) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b3 : ¬ v 3 := u7x1 (d16043 v h) (neg2 b41) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b69 : ¬ v 69 := u5x1 h.g11.c1219 b8 b78 b79 b80
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b49 : ¬ v 49 := u4x0 (d21892 v h) b80 b79 (neg2 b17)
  have b230 : ¬ v 230 := u4x1 (d21896 v h) b80 (neg2 b156) (neg2 b17)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b29 : ¬ v 29 := u4x1 h.g6.c536 (neg2 b25) (neg2 b41) (neg2 b45)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b194 : v 194 := u4x1 (d21895 v h) b230 (neg2 b156) (neg2 b17)
  have b2 : ¬ v 2 := u3x2 (d20413 v h) (neg2 b7) (neg2 b20)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b34 : v 34 := u4x1 (d19501 v h) (neg2 b194) b2 (neg2 b158)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b50 : ¬ v 50 := u5x0 (d21856 v h) b79 (neg2 b34) b80 (neg2 b20)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b52 : v 52 := u5x3 h.g38.c4959 b8 b122 b44 b230
  have b204 : ¬ v 204 := u5x3 h.g38.c4956 b8 b122 b44 b230
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b132 : v 132 := u5x1 h.g41.c5342 b29 b168 b204 (neg2 b244)
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b11 : v 11 := u6x3 (d16826 v h) (neg2 b132) b44 b2 b8 b4
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  exact u4x4 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52) (neg2 b54)

theorem d21899 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b111 : ¬ v 111 := u3x0 h.g22.c3181 (neg2 b87) b44
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u3x0 (d21894 v h) (neg2 b156) (neg2 b17)
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b77 : v 77 := u3x0 (d21897 v h) (neg2 b156) (neg2 b17)
  have b80 : v 80 := u3x0 (d21898 v h) (neg2 b156) (neg2 b17)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  exact u12x12 (d20094 v h) (neg2 b87) b42 b44 b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26

theorem d21900 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b77 : v 77 := u4x1 (d21829 v h) b80 (neg2 b2) (neg2 b17)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b189 : v 189 := u6x5 (d20929 v h) (neg2 b34) b153 b78 (neg2 b2) b80
  exact u6x6 (d21498 v h) b33 (neg2 b79) (neg2 b41) (neg2 b189) b3 (neg2 b17)

theorem d21901 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 230 ∨ v 194 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b2 : ¬ v 2 := u4x0 (d21900 v h) (neg2 b8) b80 (neg2 b17)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b71 : v 71 := u7x0 (d19667 v h) b42 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b189 : ¬ v 189 := u4x2 (d21491 v h) (neg2 b71) b33 b3
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b7 : v 7 := u4x0 (d19563 v h) b36 b44 b189
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b49 : ¬ v 49 := u4x0 (d21892 v h) b80 b79 (neg2 b17)
  have b50 : ¬ v 50 := u5x0 (d21856 v h) b79 (neg2 b34) b80 (neg2 b20)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b53 : v 53 := u5x1 h.g19.c2469 b49 b66 (neg2 b91) b68
  have b54 : v 54 := u5x2 h.g19.c2514 b50 b69 (neg2 b91) b72
  have b38 : ¬ v 38 := u4x1 h.g7.c667 (neg2 b37) (neg2 b53) (neg2 b54)
  have b46 : ¬ v 46 := u4x1 h.g8.c723 (neg2 b45) (neg2 b53) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g4.c331 (neg2 b10) (neg2 b53) (neg2 b54)
  exact u5x5 h.g42.c5576 b12 b38 b46 b194 b230

theorem d21902 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 7 ∨ v 189 ∨ ¬ v 10 ∨ ¬ v 71 ∨ v 122 ∨ v 4 ∨ v 3 ∨ ¬ v 8 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c19 (neg2 b7) (neg2 b8) (neg2 b10)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b12 : v 12 := u6x0 (d19679 v h) b46 (neg2 b71) b4 b122 b3
  have b11 : ¬ v 11 := u4x1 h.g0.c20 (neg2 b7) (neg2 b8) (neg2 b12)
  have b38 : ¬ v 38 := u4x3 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37)
  exact u4x4 (d19571 v h) b11 b38 b46 b189

theorem d21903 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : ¬ v 2 := u4x0 (d21900 v h) (neg2 b8) b80 (neg2 b17)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b71 : v 71 := u7x0 (d19667 v h) b42 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b189 : ¬ v 189 := u4x2 (d21491 v h) (neg2 b71) b33 b3
  have b7 : v 7 := u4x0 (d19563 v h) b36 b44 b189
  have b46 : v 46 := u9x0 (d21902 v h) (neg2 b7) b189 (neg2 b10) (neg2 b71) b122 b4 b3 (neg2 b8)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b79 : ¬ v 79 := u5x3 h.g14.c1620 b26 b69 b30 b72
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u6x6 (d21901 v h) b79 b230 b194 (neg2 b8) b80 (neg2 b17)

theorem d21904 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 238 ∨ v 202 ∨ v 71 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 34 ∨ v 8 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inl z))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21905 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 70 ∨ v 34 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b8 : ¬ v 8 := u3x0 (d21903 v h) b80 (neg2 b17)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b77 : v 77 := u4x1 (d21829 v h) b80 (neg2 b2) (neg2 b17)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b3 : v 3 := u9x0 (d21904 v h) b238 b202 b71 (neg2 b77) (neg2 b70) b34 b8 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b72 : ¬ v 72 := u7x4 (d20057 v h) b4 b120 b156 b118 b154 (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b85 : ¬ v 85 := u5x1 h.g17.c2213 b42 b46 b71 b72
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21906 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 34 ∨ v 8 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b189 : v 189 := u3x2 (d19729 v h) b2 b34
  have b194 : ¬ v 194 := u4x0 (d19503 v h) b34 b42 b2
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  exact u3x3 (d17385 v h) b275 b2 (neg2 b230)

theorem d21907 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b8 : ¬ v 8 := u3x0 (d21903 v h) b80 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b2 : v 2 := u4x0 (d21906 v h) b34 b8 (neg2 b17)
  have b77 : v 77 := u4x1 (d21829 v h) b80 (neg2 b2) (neg2 b17)
  have b70 : ¬ v 70 := u5x1 (d21905 v h) (neg2 b2) b34 b80 (neg2 b17)
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  exact u2x2 (d12720 v h) b101 b70

theorem d21908 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b34 : v 34 := u3x0 (d21907 v h) b80 (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b204 : ¬ v 204 := u4x3 (d19565 v h) b7 b36 b44
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b58 : v 58 := u5x4 h.g36.c4548 b26 b132 b42 b204
  have b37 : v 37 := u5x1 h.g17.c2065 b36 b78 b39 b80
  have b60 : ¬ v 60 := u3x2 (d20415 v h) (neg2 b58) (neg2 b20)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g21.c3040 b60 b61 b78 b63 b80

theorem d21909 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b2 : ¬ v 2 := u3x0 (d21908 v h) b80 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b34 : v 34 := u3x0 (d21907 v h) b80 (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b8 : ¬ v 8 := u3x0 (d21903 v h) b80 (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b230 : v 230 := u5x4 h.g39.c5007 b8 b36 b44 b194
  have b60 : v 60 := u5x4 h.g39.c5009 b8 b36 b44 b194
  have b58 : ¬ v 58 := u3x0 (d20415 v h) (neg2 b20) (neg2 b60)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b228 : v 228 := u5x3 (d16901 v h) b94 b226 (neg2 b230) b229
  have b79 : ¬ v 79 := u3x1 h.g31.c3942 (neg2 b228) b26
  have b49 : ¬ v 49 := u4x0 (d21892 v h) b80 b79 (neg2 b17)
  have b50 : ¬ v 50 := u5x0 (d21856 v h) b79 (neg2 b34) b80 (neg2 b20)
  exact u4x4 (d9959 v h) b50 (neg2 b230) b49 (neg2 b158)

theorem d21910 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b8 : ¬ v 8 := u3x0 (d21903 v h) b80 (neg2 b17)
  have b34 : v 34 := u3x0 (d21907 v h) b80 (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b2 : ¬ v 2 := u3x0 (d21908 v h) b80 (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : v 194 := u3x0 (d21909 v h) b80 (neg2 b17)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b52 : v 52 := u5x3 h.g39.c5013 b8 b36 b44 b230
  have b49 : ¬ v 49 := u4x2 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b52)
  have b50 : ¬ v 50 := u3x0 (d20411 v h) (neg2 b20) (neg2 b52)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b192 : v 192 := u5x3 (d16894 v h) b90 (neg2 b194) b190 b193
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b67 : ¬ v 67 := u3x1 h.g28.c3707 (neg2 b192) b2
  have b79 : ¬ v 79 := u3x1 h.g28.c3710 (neg2 b192) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3248 (neg2 b91) b50
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b69 : ¬ v 69 := u5x1 h.g11.c1219 b8 b78 b79 b80
  have b10 : v 10 := u5x1 h.g11.c1246 b8 b78 b79 b80
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b71 : ¬ v 71 := u3x1 h.g28.c3708 (neg2 b192) b4
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u7x7 (d20057 v h) b4 b120 b156 b118 (neg2 b72) b154 (neg2 b70)

theorem d21911 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 3 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b88 : ¬ v 88 := u5x4 h.g18.c2358 b44 (neg2 b85) b78 b79
  have b33 : ¬ v 33 := u7x0 (d19028 v h) (neg2 b41) (neg2 b17) (neg2 b20) b79 b78 b77
  have b15 : v 15 := u4x2 (d7900 v h) b79 b78 b7
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b189 : ¬ v 189 := u6x3 (d21494 v h) b33 (neg2 b80) b34 b3 (neg2 b17)
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  exact u5x5 h.g20.c2657 b52 b77 b78 b79 b56

theorem d21912 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 37 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b33 : ¬ v 33 := u8x1 (d21495 v h) b71 b42 (neg2 b41) (neg2 b80) b34 b69 b26
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b189 : ¬ v 189 := u4x2 (d19447 v h) (neg2 b72) b33 b3
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  exact u4x4 (d19563 v h) b7 b36 b44 b189

theorem d21913 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b79 : v 79 := u4x0 (d21911 v h) b3 b34 (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b71 : v 71 := u5x0 (d21912 v h) (neg2 b37) (neg2 b8) b34 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b47 : v 47 := u7x1 (d21487 v h) b72 b42 (neg2 b41) (neg2 b79) b69 b26
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b189 : v 189 := u4x3 (d19563 v h) b7 b36 b44
  have b39 : v 39 := u5x3 h.g16.c2012 b36 b77 b78 (neg2 b84)
  have b33 : v 33 := u6x0 (d21494 v h) (neg2 b80) b34 (neg2 b189) b3 (neg2 b17)
  exact u4x4 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41) (neg2 b47)

theorem d21914 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 12 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b37 : ¬ v 37 := u4x0 (d21913 v h) (neg2 b8) b34 (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b72 : v 72 := u7x2 (d19667 v h) b71 b42 (neg2 b41) b26 b69 (neg2 b25)
  have b33 : ¬ v 33 := u8x1 (d21495 v h) b71 b42 (neg2 b41) (neg2 b80) b34 b69 b26
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b189 : ¬ v 189 := u4x2 (d19447 v h) (neg2 b72) b33 b3
  have b36 : v 36 := u4x1 (d19563 v h) b7 b44 b189
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b11 : ¬ v 11 := u4x1 h.g0.c23 (neg2 b9) (neg2 b10) (neg2 b12)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21915 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 8 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b37 : ¬ v 37 := u4x0 (d21913 v h) (neg2 b8) b34 (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b79 : v 79 := u4x0 (d21911 v h) b3 b34 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b2 : v 2 := u2x1 (d7946 v h) (neg2 b154)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b71 : v 71 := u5x0 (d21914 v h) (neg2 b12) (neg2 b8) b34 (neg2 b17)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b21 : ¬ v 21 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b20)
  have b29 : ¬ v 29 := u4x2 h.g3.c247 (neg2 b10) (neg2 b12) (neg2 b30)
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b74 : ¬ v 74 := u7x6 (d16502 v h) b170 b275 b243 b171 b21 b242
  have b27 : v 27 := u5x0 h.g15.c1738 b29 b74 (neg2 b79) (neg2 b80)
  have b6 : v 6 := u9x8 (d16161 v h) (neg2 b71) (neg2 b27) (neg2 b70) b4 b26 (neg2 b80) (neg2 b25) b118
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d21916 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b118 : ¬ v 118 := u3x0 h.g23.c3231 (neg2 b85) b42
  have b79 : v 79 := u4x0 (d21911 v h) b3 b34 (neg2 b17)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b12 : ¬ v 12 := u4x0 (d21915 v h) (neg2 b8) b34 (neg2 b17)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d21917 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 70 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b8 : ¬ v 8 := u3x0 (d21916 v h) b34 (neg2 b17)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b2 : v 2 := u4x0 (d21906 v h) b34 b8 (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b79 : v 79 := u4x0 (d21911 v h) b3 b34 (neg2 b17)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21918 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 70 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u4x0 (d21917 v h) (neg2 b70) b34 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b8 : ¬ v 8 := u3x0 (d21916 v h) b34 (neg2 b17)
  have b2 : v 2 := u4x0 (d21906 v h) b34 b8 (neg2 b17)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b87 : ¬ v 87 := u9x0 (d20960 v h) b203 b239 b201 b237 b7 b44 b42 b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u6x5 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b72 : ¬ v 72 := u3x1 h.g22.c3186 (neg2 b112) b8
  have b88 : ¬ v 88 := u3x1 h.g23.c3189 (neg2 b112) b44
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b85 : v 85 := u4x0 h.g17.c2086 b86 b87 b88
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b48 : v 48 := u5x4 h.g18.c2359 b44 (neg2 b85) b78 b79
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  have b69 : ¬ v 69 := u5x1 h.g11.c1221 b8 b78 b79 b16
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  exact u7x7 (d19667 v h) b71 b42 b72 (neg2 b41) b26 b69 (neg2 b25)

theorem d21919 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b3 : v 3 := u4x0 (d21917 v h) (neg2 b70) b34 (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b79 : v 79 := u4x0 (d21918 v h) (neg2 b70) b34 (neg2 b17)
  have b85 : ¬ v 85 := u8x0 (d21596 v h) (neg2 b79) (neg2 b80) b42 (neg2 b41) b4 (neg2 b3) b26
  have b154 : v 154 := u8x4 (d21574 v h) (neg2 b70) (neg2 b80) (neg2 b79) b34 b4 (neg2 b3) b26
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d21920 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b8 : ¬ v 8 := u3x0 (d21916 v h) b34 (neg2 b17)
  have b2 : v 2 := u4x0 (d21906 v h) b34 b8 (neg2 b17)
  have b70 : ¬ v 70 := u3x0 (d21919 v h) b34 (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b106 : v 106 := u3x0 (d12735 v h) (neg2 b101) (neg2 b111)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b6 : ¬ v 6 := u7x0 (d21591 v h) (neg2 b79) (neg2 b80) b81 b85 (neg2 b3) (neg2 b17)
  exact u13x13 (d21831 v h) b34 b6 (neg2 b29) (neg2 b80) (neg2 b79) b190 (neg2 b106) b226 b118 (neg2 b69) (neg2 b2) b85 (neg2 b17)

theorem d21921 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b34 : v 34 := u2x0 (d21920 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u6x3 (d21472 v h) b156 b157 (neg2 b34) b3 (neg2 b17)
  have b189 : v 189 := u5x4 (d20912 v h) (neg2 b20) (neg2 b34) b153 (neg2 b2)
  have b71 : ¬ v 71 := u4x0 (d21491 v h) b33 (neg2 b189) b3
  have b72 : ¬ v 72 := u4x0 (d19447 v h) b33 (neg2 b189) b3
  exact u7x7 (d19667 v h) b71 b42 b72 (neg2 b41) b26 b69 (neg2 b25)

theorem d21922 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 70 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b3 : v 3 := u2x0 (d21921 v h) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b34 : v 34 := u2x0 (d21920 v h) (neg2 b17)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : ¬ v 156 := u2x0 (d21899 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u6x5 (d20812 v h) b79 (neg2 b17) (neg2 b41) (neg2 b3) b78
  have b101 : ¬ v 101 := u3x0 (d21529 v h) b111 b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b87 : ¬ v 87 := u12x0 (d20094 v h) b42 b44 b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b2 : v 2 := u6x0 (d18009 v h) b156 b101 b157 (neg2 b41) (neg2 b3)
  have b158 : ¬ v 158 := u5x3 (d16887 v h) b86 b157 b156 b154
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b168 : ¬ v 168 := u5x1 (d17177 v h) b7 b167 b165 b166
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u4x3 (d19565 v h) b7 b36 b44
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d21923 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x0 (d21921 v h) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b34 : v 34 := u2x0 (d21920 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u3x0 (d21922 v h) (neg2 b70) (neg2 b17)
  have b85 : ¬ v 85 := u8x0 (d21596 v h) (neg2 b79) (neg2 b80) b42 (neg2 b41) b4 (neg2 b3) b26
  have b154 : v 154 := u7x6 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26
  exact u2x2 h.g25.c3458 (neg2 b154) b85

theorem d21924 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b20 : v 20 := u2x0 (d21772 v h) (neg2 b17)
  have b41 : v 41 := u2x0 (d21890 v h) (neg2 b17)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b80 : v 80 := u2x0 (d21910 v h) (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b34 : v 34 := u2x0 (d21920 v h) (neg2 b17)
  have b33 : ¬ v 33 := u3x2 (d20385 v h) (neg2 b17) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b3 : v 3 := u2x0 (d21921 v h) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b70 : ¬ v 70 := u2x0 (d21923 v h) (neg2 b17)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u4x2 (d21695 v h) b70 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b111 : v 111 := u3x1 (d21529 v h) (neg2 b101) b26
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b79 : v 79 := u6x0 (d20812 v h) (neg2 b17) (neg2 b41) (neg2 b3) b78 b77
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b88 : ¬ v 88 := u5x4 h.g17.c2223 b42 b45 b70 b71
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  exact u13x13 (d21598 v h) (neg2 b86) b45 b10 b190 b226 b118 b192 b120 b228 b229 b193 b121 b42

theorem d21925 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected z)
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u2x2 (d7926 v h) (neg2 b73) b17

theorem d21927 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b309 : v 309 := Classical.byContradiction (fun z => rejected z)
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u2x2 (d8069 v h) (neg2 b309) b17

theorem d21928 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b337 : v 337 := Classical.byContradiction (fun z => rejected z)
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u2x2 (d8076 v h) (neg2 b337) b17

theorem d21929 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected z)
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  exact u2x2 (d8083 v h) (neg2 b365) b17

theorem d21930 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 41 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b2 : ¬ v 2 := u3x2 (d20413 v h) (neg2 b7) (neg2 b20)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  exact u3x3 (d19729 v h) b2 b34 b189

theorem d21931 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 41 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b189 : ¬ v 189 := u4x0 (d20497 v h) b2 b41 b3
  exact u3x3 (d19729 v h) b2 b34 b189

theorem d21932 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 45 ∨ ¬ v 37 ∨ v 72 ∨ v 42 ∨ v 4 ∨ v 69 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d21933 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 81 ∨ ¬ v 37 ∨ v 42 ∨ v 4 ∨ v 41 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u8x0 (d21932 v h) (neg2 b45) (neg2 b37) b72 b42 b4 b69 b34
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  exact u5x5 h.g17.c2187 b42 b69 b46 b71 (neg2 b88)

theorem d21934 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 57 ∨ ¬ v 49 ∨ v 72 ∨ v 58 ∨ v 50 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  exact u4x4 h.g9.c761 (neg2 b49) (neg2 b54) (neg2 b57) (neg2 b62)

theorem d21935 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b20 : ¬ v 20 := u6x0 (d21930 v h) (neg2 b7) (neg2 b8) b41 b3 b34
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b50 : ¬ v 50 := u5x0 (d21624 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b49 : v 49 := u4x0 (d20876 v h) b50 b3 b41
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  have b71 : v 71 := u7x0 (d21934 v h) (neg2 b57) (neg2 b49) b72 b58 b50 b69
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d21936 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 7 ∨ v 20 ∨ ¬ v 42 ∨ ¬ v 8 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b45 : v 45 := u5x1 h.g18.c2387 b44 b78 (neg2 b87) b80
  have b77 : v 77 := u5x1 h.g18.c2333 b44 b78 (neg2 b87) b80
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b21 : ¬ v 21 := u3x0 (d20377 v h) (neg2 b45) (neg2 b42)
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b6 : v 6 := u5x0 h.g10.c1120 b73 (neg2 b70) b75 b76
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b43 : v 43 := u5x0 h.g18.c2273 b73 b46 b47 b76
  have b27 : v 27 := u7x5 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b5
  exact u4x4 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d21937 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 7 ∨ v 20 ∨ ¬ v 42 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b14 : ¬ v 14 := u7x0 (d21275 v h) (neg2 b8) (neg2 b35) b189 (neg2 b7) b153 (neg2 b6)
  have b21 : ¬ v 21 := u3x0 (d20377 v h) (neg2 b45) (neg2 b42)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b31 : v 31 := u11x7 (d21549 v h) (neg2 b42) b180 b143 (neg2 b88) b250 b214 b142 (neg2 b23) b80 (neg2 b2)
  exact u3x3 (d20408 v h) (neg2 b26) (neg2 b23) (neg2 b31)

theorem d21938 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ ¬ v 42 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b157 : ¬ v 157 := u10x0 (d21937 v h) (neg2 b7) b20 (neg2 b42) (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  exact u11x11 (d21936 v h) (neg2 b87) (neg2 b38) (neg2 b7) b20 (neg2 b42) (neg2 b8) (neg2 b2) b41 b80 b3 (neg2 b26)

theorem d21939 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 42 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b79 : v 79 := u6x0 (d21935 v h) (neg2 b8) b41 b80 b3 b34
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b7 : ¬ v 7 := u9x0 (d21938 v h) b20 (neg2 b42) (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b21 : v 21 := u5x1 h.g13.c1496 b20 b78 b23 b80
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b106 : v 106 := u5x4 (d19338 v h) b107 (neg2 b77) (neg2 b2) (neg2 b26)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b44 : v 44 := u5x0 h.g18.c2390 b45 b78 b47 b80
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g3.c289 (neg2 b8) (neg2 b42) (neg2 b44)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b68 : v 68 := u9x3 (d20930 v h) b7 (neg2 b8) (neg2 b70) b3 b110 b112 b189 (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d21940 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 2 ∨ v 41 ∨ v 112 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : ¬ v 4 := u3x0 (d20416 v h) (neg2 b8) (neg2 b20)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b6 : v 6 := u5x1 (d21289 v h) b3 (neg2 b20) b17 (neg2 b2)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b74 : ¬ v 74 := u6x1 (d21300 v h) b189 b153 (neg2 b20) b17 (neg2 b2)
  have b68 : v 68 := u9x3 (d20930 v h) b7 (neg2 b8) (neg2 b70) b3 b110 b112 b189 (neg2 b6)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  exact u6x6 (d20799 v h) (neg2 b107) b116 b17 b153 b189 (neg2 b2)

theorem d21941 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 274 ∨ v 206 ∨ v 242 ∨ ¬ v 84 ∨ ¬ v 7 ∨ v 189 ∨ ¬ v 8 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d21942 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 11 ∨ v 76 ∨ ¬ v 7 ∨ ¬ v 8 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b6 : v 6 := u5x0 h.g10.c1120 b73 (neg2 b70) b75 b76
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  exact u4x4 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b8)

theorem d21943 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 218 ∨ v 254 ∨ v 32 ∨ v 184 ∨ v 255 ∨ v 148 ∨ ¬ v 79 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inl z))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b184 : ¬ v 184 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b256 : ¬ v 256 := u5x2 (d17318 v h) (neg2 b77) b32 b254 b255
  have b220 : ¬ v 220 := u5x2 (d15377 v h) b32 b218 (neg2 b77) (neg2 b79)
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d21944 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 7 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : ¬ v 20 := u6x0 (d21940 v h) (neg2 b8) (neg2 b2) b41 b112 b3
  have b42 : ¬ v 42 := u8x1 (d21939 v h) b20 (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b79 : v 79 := u6x0 (d21935 v h) (neg2 b8) b41 b80 b3 b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b147 : ¬ v 147 := u2x0 h.g25.c3416 b83
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b29 : ¬ v 29 := u8x0 (d21001 v h) (neg2 b26) (neg2 b2) b76 (neg2 b79) b153 b73 b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b37 : v 37 := u9x0 (d21941 v h) b274 b206 b242 (neg2 b84) (neg2 b7) b189 (neg2 b8) b3
  have b45 : ¬ v 45 := u8x1 (d21932 v h) (neg2 b156) (neg2 b37) b72 b42 b4 b69 b34
  have b44 : v 44 := u5x0 h.g18.c2387 b45 b78 (neg2 b87) b80
  have b66 : v 66 := u5x2 h.g17.c2144 b41 b45 (neg2 b87) b68
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b75 : v 75 := u6x0 (d21942 v h) b11 b76 (neg2 b7) (neg2 b8) (neg2 b70)
  have b21 : v 21 := u5x1 h.g13.c1493 b20 b78 (neg2 b75) b80
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b15 : v 15 := u5x1 (d16815 v h) b219 (neg2 b66) b183 b255
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b77 : ¬ v 77 := u8x0 (d21943 v h) b218 b254 b32 b184 b255 b148 (neg2 b79)
  exact u5x5 h.g13.c1439 b20 b77 b78 (neg2 b75) b80

theorem d21945 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b20 : ¬ v 20 := u6x0 (d21940 v h) (neg2 b8) (neg2 b2) b41 b112 b3
  have b42 : ¬ v 42 := u8x1 (d21939 v h) b20 (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b156 : ¬ v 156 := u8x0 (d21944 v h) (neg2 b7) (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b37 : ¬ v 37 := u4x0 h.g7.c639 (neg2 b38) (neg2 b45) (neg2 b46)
  exact u5x5 h.g17.c2062 b36 b37 b78 (neg2 b83) b80

theorem d21946 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b79 : v 79 := u6x0 (d21935 v h) (neg2 b8) b41 b80 b3 b34
  have b20 : ¬ v 20 := u6x0 (d21940 v h) (neg2 b8) (neg2 b2) b41 b112 b3
  have b42 : ¬ v 42 := u8x1 (d21939 v h) b20 (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b7 : ¬ v 7 := u7x0 (d21945 v h) (neg2 b8) b41 b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b21 : v 21 := u5x1 h.g13.c1496 b20 b78 b23 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b68 : v 68 := u9x3 (d20930 v h) b7 (neg2 b8) (neg2 b70) b3 b110 b112 b189 (neg2 b6)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

theorem d21947 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ ¬ v 42 ∨ v 20 ∨ ¬ v 2 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  exact u5x5 (d21623 v h) (neg2 b42) b79 (neg2 b2) b80 (neg2 b21)

theorem d21948 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 4 ∨ v 44 ∨ ¬ v 42 ∨ v 20 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b45 : v 45 := u5x1 h.g18.c2387 b44 b78 (neg2 b87) b80
  have b77 : v 77 := u5x1 h.g18.c2333 b44 b78 (neg2 b87) b80
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b21 : ¬ v 21 := u3x0 (d20377 v h) (neg2 b45) (neg2 b42)
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b43 : v 43 := u5x0 h.g18.c2270 b73 b46 (neg2 b87) b76
  have b27 : ¬ v 27 := u4x1 h.g6.c540 (neg2 b26) (neg2 b42) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g1.c120 (neg2 b2) (neg2 b42) (neg2 b43)
  exact u7x7 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5

theorem d21949 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 74 ∨ v 67 ∨ v 131 ∨ v 239 ∨ v 203 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 237 ∨ v 201 ∨ ¬ v 2 ∨ v 80 ∨ v 129 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b131 : ¬ v 131 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b79 : v 79 := u5x0 (d21947 v h) (neg2 b42) b20 (neg2 b2) b80
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b77 : v 77 := u5x1 (d21562 v h) (neg2 b42) (neg2 b23) b80 (neg2 b2)
  have b32 : ¬ v 32 := u3x1 (d20404 v h) (neg2 b24) (neg2 b26)
  have b48 : ¬ v 48 := u3x0 (d20387 v h) (neg2 b42) (neg2 b24)
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g44.c6334 b32 b132 b48 b204 b240

theorem d21950 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b156 : ¬ v 156 := u10x0 (d21948 v h) b4 b44 (neg2 b42) b20 b41 b80 b3 b34 (neg2 b26)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u14x0 (d21949 v h) (neg2 b74) b67 b131 b239 b203 (neg2 b42) (neg2 b7) b237 b201 (neg2 b2) b80 b129 (neg2 b26)
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b47 : v 47 := u5x3 h.g18.c2391 b44 b45 b78 (neg2 b88)
  have b46 : v 46 := u5x2 h.g17.c2160 b41 b45 b67 (neg2 b88)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g7.c642 (neg2 b38) (neg2 b46) (neg2 b47)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21951 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 4 ∨ ¬ v 42 ∨ v 8 ∨ ¬ v 2 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b45 : v 45 := u5x1 (d21698 v h) (neg2 b42) (neg2 b2) (neg2 b23) b80
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g3.c290 (neg2 b4) (neg2 b42) (neg2 b45)
  exact u5x5 h.g12.c1252 b8 b10 b78 b14 b80

theorem d21952 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 7 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b4 : v 4 := u8x0 (d21950 v h) (neg2 b42) (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b23 : ¬ v 23 := u6x0 (d21951 v h) (neg2 b4) (neg2 b42) b8 (neg2 b2) b80
  have b21 : v 21 := u5x1 h.g13.c1496 b20 b78 b23 b80
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  exact u4x4 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42) (neg2 b47)

theorem d21953 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 44 ∨ ¬ v 39 ∨ v 72 ∨ v 86 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b87 : ¬ v 87 := u5x3 h.g18.c2387 b44 b45 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b46 : v 46 := u5x2 h.g17.c2160 b41 b45 b67 (neg2 b88)
  exact u4x4 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b46) (neg2 b47)

theorem d21954 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 45 ∨ ¬ v 74 ∨ ¬ v 79 ∨ v 21 ∨ v 4 ∨ v 42 ∨ v 41 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b88 : ¬ v 88 := u3x1 h.g23.c3222 (neg2 b116) b41
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b29 : ¬ v 29 := u8x0 (d21001 v h) (neg2 b26) (neg2 b2) b76 (neg2 b79) b153 b73 b189
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b37 : ¬ v 37 := u8x2 (d21932 v h) (neg2 b156) (neg2 b45) b72 b42 b4 b69 b34
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d21955 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 23 ∨ v 189 ∨ ¬ v 2 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c420 (neg2 b23) (neg2 b24) (neg2 b39)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21956 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 4 ∨ ¬ v 7 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : ¬ v 42 := u7x0 (d21952 v h) (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b24 : ¬ v 24 := u5x0 (d21955 v h) (neg2 b23) b189 (neg2 b2) b153
  have b67 : v 67 := u5x3 h.g12.c1339 b17 b21 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b187 : ¬ v 187 := u2x0 (d16348 v h) (neg2 b67)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b45 : ¬ v 45 := u11x1 (d21954 v h) (neg2 b116) (neg2 b74) (neg2 b79) b21 b4 b42 b41 b3 b34 (neg2 b26)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b66 : v 66 := u5x2 h.g17.c2144 b41 b45 (neg2 b87) b68
  have b44 : v 44 := u5x0 h.g18.c2387 b45 b78 (neg2 b87) b80
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b77 : ¬ v 77 := u8x0 (d21943 v h) b218 b254 b32 b184 b255 b148 (neg2 b79)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b35 : ¬ v 35 := u9x1 (d21260 v h) b3 (neg2 b5) b13 b188 b68 (neg2 b70) b187 (neg2 b6)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  exact u10x10 (d18610 v h) b77 b8 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)

theorem d21957 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 44 ∨ ¬ v 21 ∨ v 4 ∨ v 42 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b81 : v 81 := u8x1 (d21933 v h) (neg2 b45) (neg2 b37) b42 b4 b41 b3 b34
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  exact u4x4 (d11564 v h) (neg2 b57) b73 (neg2 b33) (neg2 b25)

theorem d21958 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 130 ∨ v 238 ∨ v 202 ∨ v 44 ∨ ¬ v 77 ∨ v 29 ∨ v 86 ∨ v 28 ∨ v 237 ∨ v 201 ∨ v 85 ∨ v 80 ∨ v 129 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inl z))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b87 : ¬ v 87 := u5x3 h.g18.c2387 b44 b45 b78 b80
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d21959 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 77 ∨ v 29 ∨ ¬ v 21 ∨ v 4 ∨ v 42 ∨ v 28 ∨ v 237 ∨ v 201 ∨ v 168 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b79 : v 79 := u9x0 (d21957 v h) b44 (neg2 b21) b4 b42 b41 b80 b3 b34
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b45 : v 45 := u14x0 (d21958 v h) b130 b238 b202 b44 (neg2 b77) b29 b86 b28 b237 b201 b85 b80 b129
  have b156 : ¬ v 156 := u8x0 (d21932 v h) (neg2 b45) (neg2 b37) b72 b42 b4 b69 b34
  have b81 : v 81 := u8x1 (d21933 v h) (neg2 b45) (neg2 b37) b42 b4 b41 b3 b34
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b61 : ¬ v 61 := u3x1 (d20406 v h) (neg2 b58) (neg2 b21)
  exact u5x5 h.g41.c5343 b29 b132 b168 b204 b61

theorem d21960 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 4 ∨ v 154 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b157 : v 157 := u5x2 (d16636 v h) b4 b154 (neg2 b71) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d21961 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 71 ∨ ¬ v 21 ∨ v 72 ∨ ¬ v 2 ∨ v 41 ∨ v 80 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b50 : ¬ v 50 := u5x0 (d21624 v h) b79 (neg2 b2) b80 (neg2 b21)
  have b58 : ¬ v 58 := u5x0 (d21458 v h) b80 (neg2 b2) b79 (neg2 b21)
  have b49 : v 49 := u4x0 (d20876 v h) b50 b3 b41
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  exact u7x7 (d21934 v h) b71 (neg2 b57) (neg2 b49) b72 b58 b50 b69

theorem d21962 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 87 ∨ ¬ v 79 ∨ ¬ v 38 ∨ ¬ v 46 ∨ v 189 ∨ ¬ v 2 ∨ v 153 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b27 : v 27 := u3x2 h.g22.c3146 (neg2 b107) (neg2 b79)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  exact u4x4 (d19535 v h) b5 b35 b189 b153

theorem d21963 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 79 ∨ v 45 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 44 ∨ ¬ v 77 ∨ v 189 ∨ v 86 ∨ ¬ v 7 ∨ v 237 ∨ v 201 ∨ v 168 ∨ ¬ v 2 ∨ v 41 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b36 : ¬ v 36 := u4x0 h.g7.c636 (neg2 b38) (neg2 b44) (neg2 b46)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b87 : v 87 := u4x1 (d11926 v h) b41 b86 (neg2 b116)
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b66 : v 66 := u5x2 h.g17.c2144 b41 b45 (neg2 b87) b68
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b187 : ¬ v 187 := u3x0 h.g28.c3679 (neg2 b87) b41
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b107 : ¬ v 107 := u9x0 (d21962 v h) (neg2 b87) (neg2 b79) (neg2 b38) (neg2 b46) b189 (neg2 b2) b153 (neg2 b26)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b5 : v 5 := u3x2 h.g22.c3136 (neg2 b106) (neg2 b66)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b35 : v 35 := u5x1 h.g38.c4826 b27 b168 b204 b240
  have b13 : v 13 := u9x3 (d21260 v h) b3 (neg2 b35) (neg2 b5) b188 b68 (neg2 b70) b187 (neg2 b6)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  exact u5x5 h.g44.c6063 b31 b39 b47 b204 b240

theorem d21964 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 7 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : ¬ v 42 := u7x0 (d21952 v h) (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b21 : v 21 := u8x0 (d21956 v h) b4 (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b44 : v 44 := u14x0 (d21959 v h) (neg2 b77) b29 (neg2 b21) b4 b42 b28 b237 b201 b168 b41 b80 b3 b34
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b79 : v 79 := u8x0 (d21961 v h) b71 (neg2 b21) b72 (neg2 b2) b41 b80 b3
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b116 : ¬ v 116 := u17x0 (d21963 v h) (neg2 b79) b45 (neg2 b38) (neg2 b46) (neg2 b44) (neg2 b77) b189 b86 (neg2 b7) b237 b201 b168 (neg2 b2) b41 b3 (neg2 b26)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b107 : ¬ v 107 := u6x0 (d20799 v h) b116 b17 b153 b189 (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b207 : ¬ v 207 := u3x0 h.g29.c3811 (neg2 b88) b45
  have b243 : ¬ v 243 := u3x0 h.g32.c4043 (neg2 b88) b45
  have b66 : v 66 := u5x2 h.g17.c2142 b41 b45 b67 (neg2 b88)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b208 : ¬ v 208 := u5x2 (d17242 v h) (neg2 b66) b9 b207 b206
  have b244 : ¬ v 244 := u5x2 (d17290 v h) (neg2 b66) b9 b243 b242
  have b5 : v 5 := u4x2 (d16322 v h) (neg2 b66) b116 b17
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b286 : v 286 := u5x2 (d16929 v h) b244 (neg2 b77) b285 b287
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b30 : v 30 := u5x0 (d14985 v h) (neg2 b79) b22 (neg2 b77) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b163 : ¬ v 163 := u3x1 h.g47.c6639 (neg2 b286) b27
  have b127 : ¬ v 127 := u6x2 (d17116 v h) (neg2 b77) b27 b124 b125 b126
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b62 : ¬ v 62 := u4x3 h.g7.c599 (neg2 b26) (neg2 b30) (neg2 b58)
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  exact u5x5 h.g42.c5587 b22 b127 b163 b199 b62

theorem d21965 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 4 ∨ v 189 ∨ v 20 ∨ v 8 ∨ ¬ v 2 ∨ v 80 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  exact u6x6 (d19450 v h) (neg2 b6) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153

theorem d21966 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b42 : ¬ v 42 := u7x0 (d21952 v h) (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b4 : v 4 := u7x0 (d21964 v h) (neg2 b7) b41 b80 b3 b34 (neg2 b26)
  have b21 : v 21 := u8x0 (d21965 v h) (neg2 b4) b189 b20 b8 (neg2 b2) b80 b3
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b23 : ¬ v 23 := u5x0 (d21476 v h) (neg2 b2) (neg2 b21) b189 b153
  have b10 : ¬ v 10 := u3x0 (d20425 v h) (neg2 b21) (neg2 b4)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1442 b20 b78 b23 b80
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  have b71 : ¬ v 71 := u5x3 h.g12.c1258 b8 b10 (neg2 b70) b80
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b68 : ¬ v 68 := u7x0 (d21631 v h) b172 (neg2 b70) b206 b242 b9 b10
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b67 : v 67 := u5x3 h.g10.c1093 b3 b10 (neg2 b70) b68
  have b44 : v 44 := u9x1 (d21953 v h) b45 (neg2 b39) b72 b86 b41 b80 b3 b34
  have b116 : ¬ v 116 := u17x0 (d21963 v h) (neg2 b79) b45 (neg2 b38) (neg2 b46) (neg2 b44) (neg2 b77) b189 b86 (neg2 b7) b237 b201 b168 (neg2 b2) b41 b3 (neg2 b26)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d21967 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 38 ∨ ¬ v 36 ∨ v 189 ∨ v 23 ∨ v 67 ∨ ¬ v 2 ∨ v 80 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b20 : v 20 := u5x0 h.g13.c1496 b21 b78 b23 b80
  have b74 : ¬ v 74 := u6x1 (d21300 v h) b189 b153 (neg2 b20) b17 (neg2 b2)
  have b22 : ¬ v 22 := u4x1 h.g5.c412 (neg2 b20) (neg2 b36) (neg2 b38)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b68 : v 68 := u5x4 h.g12.c1346 b17 b21 b22 b67
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  exact u6x6 (d20799 v h) (neg2 b107) b116 b17 b153 b189 (neg2 b2)

theorem d21968 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 42 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : ¬ v 7 := u6x0 (d21966 v h) b41 b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u4x0 (d11056 v h) b4 b41 b3
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b21 : v 21 := u9x0 (d21967 v h) (neg2 b38) (neg2 b36) b189 b23 b67 (neg2 b2) b80 b153
  have b45 : ¬ v 45 := u3x1 (d20377 v h) (neg2 b21) (neg2 b42)
  have b44 : v 44 := u5x0 h.g18.c2390 b45 b78 b47 b80
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b68 : v 68 := u5x4 h.g17.c2165 b41 b45 b46 b47
  have b48 : v 48 := u5x4 h.g17.c2161 b41 b45 b46 b67
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b32 : ¬ v 32 := u4x1 h.g6.c545 (neg2 b26) (neg2 b42) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c638 (neg2 b36) (neg2 b44) (neg2 b48)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  exact u5x5 h.g45.c6370 b32 b40 b168 b204 b240

theorem d21969 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b7 : ¬ v 7 := u6x0 (d21966 v h) b41 b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b4 : v 4 := u7x0 (d21968 v h) (neg2 b42) b41 b80 b3 b34 (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b21 : ¬ v 21 := u3x1 (d20425 v h) (neg2 b10) (neg2 b4)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b20 : v 20 := u5x0 h.g13.c1496 b21 b78 b23 b80
  have b44 : v 44 := u5x0 h.g18.c2390 b45 b78 b47 b80
  exact u3x3 (d20412 v h) (neg2 b44) (neg2 b42) (neg2 b20)

theorem d21970 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b7 : ¬ v 7 := u6x0 (d21966 v h) b41 b80 b3 b34 (neg2 b26)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b42 : ¬ v 42 := u6x0 (d21969 v h) b41 b80 b3 b34 (neg2 b26)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b21 : v 21 := u9x0 (d21967 v h) (neg2 b38) (neg2 b36) b189 b23 b67 (neg2 b2) b80 b153
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b20 : ¬ v 20 := u5x1 (d20685 v h) (neg2 b21) b153 b189 (neg2 b2)
  have b87 : ¬ v 87 := u3x1 h.g22.c3181 (neg2 b111) b44
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1444 b20 b78 b23 b24
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b37) (neg2 b38)
  have b28 : v 28 := u14x6 (d21959 v h) b44 (neg2 b77) b29 (neg2 b21) b4 b42 b237 b201 b168 b41 b80 b3 b34
  have b66 : v 66 := u5x2 h.g17.c2142 b41 b45 b67 (neg2 b88)
  have b30 : ¬ v 30 := u4x1 h.g6.c524 (neg2 b28) (neg2 b36) (neg2 b38)
  have b5 : v 5 := u4x2 (d16322 v h) (neg2 b66) b116 b17
  have b27 : v 27 := u5x4 (d14985 v h) b30 (neg2 b79) b22 (neg2 b77)
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21971 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : v 2 := u4x0 (d21931 v h) b41 b3 b34
  have b8 : ¬ v 8 := u6x0 (d21946 v h) b41 b80 b3 b34 (neg2 b26)
  have b7 : ¬ v 7 := u6x0 (d21966 v h) b41 b80 b3 b34 (neg2 b26)
  have b13 : v 13 := u4x1 (d7904 v h) b80 b78 b7
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b42 : ¬ v 42 := u6x0 (d21969 v h) b41 b80 b3 b34 (neg2 b26)
  have b189 : ¬ v 189 := u5x2 (d18862 v h) b41 b42 b3 b101
  have b4 : v 4 := u6x0 (d21970 v h) b41 b80 b3 b34 (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b21 : ¬ v 21 := u3x1 (d20425 v h) (neg2 b10) (neg2 b4)
  have b6 : ¬ v 6 := u6x0 (d19450 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b20 : v 20 := u5x0 h.g13.c1496 b21 b78 b23 b80
  exact u5x5 (d21289 v h) b3 b6 (neg2 b20) b17 (neg2 b2)

theorem d21972 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 68 ∨ ¬ v 39 ∨ v 189 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u9x2 (d20940 v h) (neg2 b8) (neg2 b7) (neg2 b39) b68 b3 (neg2 b70) b189 (neg2 b6)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b14 : ¬ v 14 := u7x0 (d21275 v h) (neg2 b8) (neg2 b35) b189 (neg2 b7) b153 (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d21973 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 44 ∨ v 8 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 39 ∨ v 4 ∨ v 42 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b47 : v 47 := u5x3 h.g18.c2390 b44 b45 b78 b80
  have b87 : ¬ v 87 := u5x3 h.g18.c2387 b44 b45 b78 b80
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b111 : v 111 := u5x3 (d17371 v h) (neg2 b85) b44 b110 b112
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b46 : v 46 := u5x2 h.g17.c2213 b42 (neg2 b85) b71 b72
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  exact u4x4 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b46) (neg2 b47)

theorem d21974 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 44 ∨ v 148 ∨ v 32 ∨ v 254 ∨ v 218 ∨ ¬ v 79 ∨ v 182 ∨ v 80 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b85 : ¬ v 85 := u5x1 h.g18.c2363 b44 b78 b47 b80
  have b77 : v 77 := u5x1 h.g18.c2336 b44 b78 b47 b80
  have b184 : ¬ v 184 := u4x1 (d17208 v h) b85 b182 b183
  exact u8x8 (d21943 v h) (neg2 b77) b218 b254 b32 b184 b255 b148 (neg2 b79)

theorem d21975 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 206 ∨ v 242 ∨ v 170 ∨ ¬ v 84 ∨ ¬ v 74 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d21976 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 37 ∨ v 8 ∨ v 148 ∨ v 72 ∨ ¬ v 84 ∨ v 32 ∨ v 254 ∨ v 218 ∨ ¬ v 39 ∨ ¬ v 79 ∨ v 4 ∨ v 42 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b148 : ¬ v 148 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b45 : v 45 := u11x0 (d21973 v h) b44 b8 b72 (neg2 b84) (neg2 b39) b4 b42 b80 b3 b34
  have b47 : v 47 := u9x0 (d21974 v h) b44 b148 b32 b254 b218 (neg2 b79) b182 b80
  exact u4x4 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45) (neg2 b47)

theorem d21977 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 44 ∨ v 72 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 39 ∨ ¬ v 23 ∨ ¬ v 79 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 41 ∨ v 69 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x0 h.g5.c418 (neg2 b23) (neg2 b38) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b27 : v 27 := u9x6 (d14977 v h) (neg2 b46) (neg2 b44) (neg2 b79) b73 b22 (neg2 b7) (neg2 b41) (neg2 b25)
  have b5 : v 5 := u4x2 (d7895 v h) b76 b11 b13
  exact u4x4 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26) (neg2 b27)

theorem d21978 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 21 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b6 : v 6 := u3x2 h.g22.c3137 (neg2 b106) (neg2 b70)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b41 : v 41 := u5x0 (d21971 v h) b80 b3 b34 (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b146 : ¬ v 146 := u2x0 h.g25.c3408 b82
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b24 : ¬ v 24 := u5x0 (d21955 v h) (neg2 b23) b189 (neg2 b2) b153
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b67 : v 67 := u5x3 h.g12.c1339 b17 b21 (neg2 b74) b24
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b15 : v 15 := u5x4 (d11798 v h) (neg2 b67) b182 b254 b218
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b76 : ¬ v 76 := u4x0 (d16438 v h) b115 b17 (neg2 b74)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b29 : ¬ v 29 := u8x0 (d21001 v h) (neg2 b26) (neg2 b2) b76 (neg2 b79) b153 b73 b189
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b147 : ¬ v 147 := u3x0 h.g25.c3420 (neg2 b79) b32
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b148 : ¬ v 148 := u4x1 (d17152 v h) b81 b147 b146
  have b8 : ¬ v 8 := u7x0 (d21972 v h) b68 (neg2 b39) b189 (neg2 b6) (neg2 b7) b3
  have b37 : v 37 := u7x0 (d21975 v h) b206 b242 b170 (neg2 b84) (neg2 b74) b21
  have b44 : v 44 := u16x0 (d21976 v h) (neg2 b37) b8 b148 b72 (neg2 b84) b32 b254 b218 (neg2 b39) (neg2 b79) b4 b42 b80 b3 b34
  have b71 : v 71 := u14x0 (d21977 v h) (neg2 b44) b72 (neg2 b84) b76 (neg2 b39) (neg2 b23) (neg2 b79) (neg2 b7) (neg2 b2) (neg2 b41) b69 b34 (neg2 b26)
  have b77 : v 77 := u5x1 h.g11.c1204 b8 (neg2 b70) (neg2 b71) b80
  have b184 : ¬ v 184 := u5x2 (d17214 v h) (neg2 b77) b32 b182 b183
  exact u8x8 (d21943 v h) (neg2 b77) b218 b254 b32 b184 b255 b148 (neg2 b79)

theorem d21979 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 7 ∨ v 4 ∨ ¬ v 2 ∨ v 80 ∨ v 3 ∨ v 34 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b309 : ¬ v 309 := u1x0 (d21927 v h) 
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b189 : v 189 := u9x0 (d21978 v h) b21 (neg2 b7) b4 (neg2 b2) b80 b3 b34 (neg2 b26)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b310 : v 310 := u6x2 (d16976 v h) (neg2 b244) b21 (neg2 b74) b311 b309
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  exact u3x3 h.g45.c6476 (neg2 b266) (neg2 b176) b22

theorem d21980 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 72 ∨ v 44 ∨ ¬ v 37 ∨ v 4 ∨ v 42 ∨ v 80 ∨ v 3 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b85 : ¬ v 85 := u5x1 h.g18.c2357 b44 b78 b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b71 : ¬ v 71 := u5x0 (d21960 v h) b4 b154 b3 b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d21981 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 68 ∨ ¬ v 8 ∨ ¬ v 37 ∨ v 189 ∨ ¬ v 7 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b14 : ¬ v 14 := u7x0 (d21275 v h) (neg2 b8) (neg2 b35) b189 (neg2 b7) b153 (neg2 b6)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d21982 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 79 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b73 : ¬ v 73 := u1x0 (d21925 v h) 
  have b17 : ¬ v 17 := u1x0 (d21924 v h) 
  have b20 : ¬ v 20 := u3x1 (d20413 v h) (neg2 b7) (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b27 : ¬ v 27 := u10x3 (d21240 v h) b3 b163 (neg2 b7) b6 (neg2 b26) b20 (neg2 b158) b17 (neg2 b2)
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d21983 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 8 ∨ v 189 ∨ v 9 ∨ v 29 ∨ ¬ v 7 ∨ ¬ v 2 ∨ v 86 ∨ v 3 ∨ ¬ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b6 : v 6 := u6x0 (d21982 v h) (neg2 b79) (neg2 b7) (neg2 b2) b3 (neg2 b26)
  have b5 : ¬ v 5 := u4x0 h.g0.c14 (neg2 b7) (neg2 b6) (neg2 b8)
  have b68 : v 68 := u7x1 (d21981 v h) (neg2 b6) (neg2 b8) (neg2 b37) b189 (neg2 b7) b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  exact u7x7 (d21631 v h) (neg2 b68) b172 (neg2 b70) b206 b242 b9 b10

end Cached8101.EightSquare
