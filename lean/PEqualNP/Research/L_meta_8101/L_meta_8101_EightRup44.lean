import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup43

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d21159 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ ¬ v 84 ∨ v 16 ∨ ¬ v 73 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  exact u10x10 (d21154 v h) b230 b194 b158 b16 (neg2 b73) (neg2 b29) (neg2 b79) (neg2 b69) (neg2 b2) (neg2 b78)

theorem d21160 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b189 : v 189 := u6x0 (d21138 v h) b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b6 : v 6 := u6x0 (d21144 v h) b80 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b16 : ¬ v 16 := u6x0 (d21151 v h) (neg2 b5) (neg2 b6) (neg2 b79) (neg2 b3) (neg2 b78)
  have b20 : v 20 := u7x0 (d21155 v h) (neg2 b6) (neg2 b189) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b84 : v 84 := u8x0 (d21158 v h) (neg2 b20) b19 b27 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u10x1 (d21156 v h) (neg2 b84) b238 b237 b7 (neg2 b20) b156 b153 b26 (neg2 b78)
  have b34 : v 34 := u9x0 (d21159 v h) b158 (neg2 b84) b16 (neg2 b73) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b52 : v 52 := u4x0 (d19597 v h) b7 b153 b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b50 : ¬ v 50 := u3x0 (d20411 v h) (neg2 b20) (neg2 b52)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b168 : ¬ v 168 := u6x1 (d20892 v h) b28 b167 (neg2 b78) (neg2 b79) b85
  exact u5x5 h.g35.c4534 b26 b132 b168 b50 b240

theorem d21162 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 313 ∨ v 274 ∨ v 168 ∨ v 30 ∨ ¬ v 158 ∨ v 34 ∨ v 7 ∨ v 28 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b275 : v 275 := u4x1 (d16910 v h) b274 (neg2 b240) b7
  have b315 : v 315 := u6x2 (d16982 v h) (neg2 b240) b28 (neg2 b78) b314 b313
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u2x2 h.g49.c6876 (neg2 b315) b212

theorem d21163 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 34 ∨ v 189 ∨ v 8 ∨ v 7 ∨ v 28 ∨ ¬ v 27 ∨ v 70 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b30 : ¬ v 30 := u5x0 (d19322 v h) (neg2 b27) b189 b153 (neg2 b29)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b139 : ¬ v 139 := u3x0 h.g24.c3370 (neg2 b80) b30
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b204 : v 204 := u12x0 (d21162 v h) b313 b274 b168 b30 (neg2 b158) b34 b7 b28 b26 (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  exact u4x4 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50) (neg2 b54)

theorem d21164 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 20 ∨ v 6 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b158 : ¬ v 158 := u12x0 (d21163 v h) b34 b189 b8 b7 b28 (neg2 b27) b70 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21165 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 29 ∨ ¬ v 156 ∨ ¬ v 158 ∨ ¬ v 189 ∨ ¬ v 20 ∨ v 6 ∨ v 121 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g36.c4594 b26 b34 (neg2 b158) b240
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b43 : ¬ v 43 := u4x2 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b45)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d21166 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 189 ∨ ¬ v 20 ∨ v 6 ∨ ¬ v 80 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b34 : v 34 := u11x0 (d21165 v h) (neg2 b29) (neg2 b156) (neg2 b158) (neg2 b189) (neg2 b20) b6 b121 b153 (neg2 b17) (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b240 : v 240 := u5x4 h.g35.c4537 b26 b132 (neg2 b158) b204
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b274 : v 274 := u4x0 (d16910 v h) b275 (neg2 b240) b7
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  exact u3x3 (d12729 v h) (neg2 b172) b10 b261

theorem d21167 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 244 ∨ v 158 ∨ v 6 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5234 b10 b158 b194 (neg2 b244)
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21168 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b189 : v 189 := u7x0 (d21164 v h) (neg2 b20) b6 b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b158 : ¬ v 158 := u8x0 (d21166 v h) (neg2 b189) (neg2 b20) b6 (neg2 b80) b153 (neg2 b17) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1654 b26 b70 b71 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b34 : v 34 := u7x0 (d21167 v h) (neg2 b244) b158 b6 (neg2 b80) (neg2 b17) (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b168 : v 168 := u5x2 h.g36.c4555 b26 (neg2 b122) b204 b240
  exact u6x6 (d20951 v h) b28 (neg2 b168) b166 b85 (neg2 b78) (neg2 b80)

theorem d21169 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 132 ∨ v 203 ∨ v 201 ∨ v 168 ∨ ¬ v 7 ∨ ¬ v 156 ∨ ¬ v 5 ∨ v 27 ∨ v 89 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b202 : ¬ v 202 := u3x0 h.g29.c3779 (neg2 b95) b60
  have b204 : v 204 := u5x3 h.g37.c4774 b27 b132 b168 b59
  exact u5x5 (d17232 v h) b89 b203 b201 (neg2 b204) b202

theorem d21170 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 168 ∨ v 8 ∨ ¬ v 7 ∨ v 130 ∨ ¬ v 158 ∨ v 27 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b95 : ¬ v 95 := u11x0 (d21169 v h) b132 b203 b201 b168 (neg2 b7) (neg2 b156) (neg2 b5) b27 b89 (neg2 b2)
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21171 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 36 ∨ ¬ v 84 ∨ v 281 ∨ v 277 ∨ v 8 ∨ v 172 ∨ v 373 ∨ v 20 ∨ ¬ v 73 ∨ ¬ v 69 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b374 : v 374 := u5x3 (d17086 v h) (neg2 b240) b36 (neg2 b84) b373
  have b283 : v 283 := u6x4 (d16925 v h) (neg2 b240) b20 (neg2 b73) b282 b281
  have b279 : v 279 := u5x1 (d16915 v h) b172 (neg2 b69) b277 b280
  have b220 : v 220 := u2x1 h.g55.c7365 (neg2 b374)
  have b16 : v 16 := u3x2 h.g46.c6585 (neg2 b279) (neg2 b220)
  have b24 : v 24 := u3x2 h.g47.c6618 (neg2 b283) (neg2 b220)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d21172 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 244 ∨ ¬ v 28 ∨ ¬ v 7 ∨ v 127 ∨ v 122 ∨ v 34 ∨ ¬ v 158 ∨ v 20 ∨ v 10 ∨ ¬ v 29 ∨ ¬ v 73 ∨ v 19 ∨ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b204 : v 204 := u5x3 h.g36.c4591 b26 b34 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g36.c4594 b26 b34 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b235 : ¬ v 235 := u6x1 (d16926 v h) b19 (neg2 b73) b282 b283 b281
  have b44 : ¬ v 44 := u4x2 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b45)
  exact u5x5 h.g39.c5040 b20 b127 b44 b52 b235

theorem d21173 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 158 ∨ v 189 ∨ v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b130 : ¬ v 130 := u2x0 h.g24.c3308 b83
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b28 : v 28 := u11x0 (d21170 v h) b168 b8 (neg2 b7) b130 (neg2 b158) b27 (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b36 : ¬ v 36 := u6x2 (d21128 v h) (neg2 b28) (neg2 b7) b189 (neg2 b29) b153
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b240 : ¬ v 240 := u12x0 (d21171 v h) b36 (neg2 b84) b281 b277 b8 b172 b373 b20 (neg2 b73) (neg2 b69) (neg2 b17)
  have b204 : v 204 := u5x3 h.g36.c4591 b26 b34 (neg2 b158) b240
  have b244 : ¬ v 244 := u15x1 (d21172 v h) b240 (neg2 b28) (neg2 b7) b127 b122 b34 (neg2 b158) b20 b10 (neg2 b29) (neg2 b73) b19 b26 (neg2 b2)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

theorem d21174 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 7 ∨ v 270 ∨ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 (d17377 v h) b132 b271 b272 b270

theorem d21175 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 158 ∨ v 189 ∨ v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b7 : ¬ v 7 := u10x0 (d21173 v h) b34 (neg2 b158) b189 b20 (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  exact u5x5 h.g40.c5261 b21 b127 b163 b199 (neg2 b244)

theorem d21176 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 240 ∨ v 168 ∨ v 36 ∨ v 8 ∨ ¬ v 7 ∨ ¬ v 158 ∨ v 20 ∨ v 27 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b130 : v 130 := u11x4 (d21170 v h) b28 b168 b8 (neg2 b7) (neg2 b158) b27 (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b238 : v 238 := u6x4 (d17285 v h) b20 (neg2 b73) (neg2 b240) b239 b237
  have b83 : v 83 := u2x1 h.g24.c3308 (neg2 b130)
  exact u3x3 h.g32.c4009 (neg2 b238) (neg2 b83) b36

theorem d21177 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 261 ∨ v 36 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b28 : v 28 := u13x0 (d21176 v h) (neg2 b240) b168 b36 b8 (neg2 b7) (neg2 b158) b20 b27 (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b279 : v 279 := u5x1 (d16915 v h) b172 (neg2 b69) b277 b280
  have b208 : v 208 := u2x1 h.g46.c6578 (neg2 b279)
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b204 : ¬ v 204 := u3x1 h.g46.c6582 (neg2 b279) b8
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b235 : ¬ v 235 := u5x4 h.g38.c4827 b27 b35 b168 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : ¬ v 127 := u5x0 (d17379 v h) b27 b271 b272 b270
  have b45 : v 45 := u5x2 h.g40.c5281 b21 b127 (neg2 b208) b235
  have b44 : v 44 := u5x2 h.g39.c5008 b8 b36 b194 (neg2 b240)
  exact u4x4 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d21178 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ v 36 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 110 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b240 : ¬ v 240 := u12x0 (d21177 v h) b261 b36 (neg2 b7) b35 (neg2 b158) b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b204 : v 204 := u5x3 h.g38.c4826 b27 b35 b168 b240
  have b51 : v 51 := u5x3 h.g38.c4832 b27 b35 b168 b240
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b44 : v 44 := u5x2 h.g39.c5013 b8 b36 b52 b230
  have b90 : ¬ v 90 := u3x1 h.g22.c3174 (neg2 b110) b52
  have b202 : ¬ v 202 := u2x0 h.g29.c3772 b91
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b201 : ¬ v 201 := u2x0 h.g29.c3764 b90
  have b45 : v 45 := u11x1 (d20088 v h) (neg2 b87) b43 b21 (neg2 b73) b126 b234 b198 b124 b196 b19
  have b203 : v 203 := u6x2 (d17237 v h) b8 (neg2 b69) b201 (neg2 b204) b202
  have b28 : ¬ v 28 := u4x0 h.g6.c551 (neg2 b29) (neg2 b44) (neg2 b45)
  exact u3x3 h.g29.c3784 (neg2 b203) (neg2 b80) b28

theorem d21179 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 110 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b261 : v 261 := u12x0 (d21178 v h) b36 (neg2 b7) b35 (neg2 b158) b20 (neg2 b6) (neg2 b110) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b266 : v 266 := u3x1 (d12734 v h) (neg2 b271) (neg2 b261)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u6x6 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162 b160

theorem d21180 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ ¬ v 36 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 21 ∨ ¬ v 5 ∨ v 27 ∨ ¬ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b37 : v 37 := u5x1 h.g40.c5315 b21 b163 b199 (neg2 b244)
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d21181 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 189 ∨ v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b34 : v 34 := u9x0 (d21175 v h) (neg2 b158) b189 b20 (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u10x0 (d21179 v h) (neg2 b34) (neg2 b158) b20 (neg2 b6) (neg2 b110) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b274 : v 274 := u10x0 (d21180 v h) (neg2 b36) b7 (neg2 b34) (neg2 b158) b21 (neg2 b5) b27 (neg2 b17) (neg2 b2)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b271 : ¬ v 271 := u6x1 (d15085 v h) (neg2 b29) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u2x2 (d7544 v h) (neg2 b272) b267

theorem d21182 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 230 ∨ v 194 ∨ ¬ v 120 ∨ v 158 ∨ v 189 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 162 ∨ v 126 ∨ v 198 ∨ v 196 ∨ v 160 ∨ v 124 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 80 ∨ v 153 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b28 : ¬ v 28 := u6x0 (d21128 v h) (neg2 b7) (neg2 b36) b189 (neg2 b29) b153
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b270 : v 270 := u4x3 (d17377 v h) b132 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b166 : v 166 := u6x2 (d20951 v h) b28 (neg2 b168) b85 (neg2 b78) (neg2 b80)
  have b87 : v 87 := u2x1 h.g26.c3540 (neg2 b166)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b43 : v 43 := u9x4 (d20483 v h) (neg2 b87) b126 b198 b19 (neg2 b73) b124 b196 b266
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d21183 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 239 ∨ v 237 ∨ v 7 ∨ ¬ v 120 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 162 ∨ v 126 ∨ v 198 ∨ v 196 ∨ v 160 ∨ v 124 ∨ v 19 ∨ v 89 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b238 : v 238 := u5x3 (d17281 v h) b7 (neg2 b240) b239 b237
  have b95 : v 95 := u2x1 h.g31.c4004 (neg2 b238)
  have b58 : v 58 := u3x2 h.g23.c3249 (neg2 b120) (neg2 b95)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b125 : ¬ v 125 := u3x0 h.g24.c3282 (neg2 b95) b59
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  exact u5x5 h.g39.c5017 b20 b127 b163 b199 (neg2 b240)

theorem d21184 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 28 ∨ ¬ v 120 ∨ v 20 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 126 ∨ v 198 ∨ v 196 ∨ v 124 ∨ v 19 ∨ ¬ v 80 ∨ v 85 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b166 : v 166 := u6x2 (d20951 v h) b28 (neg2 b168) b85 (neg2 b78) (neg2 b80)
  have b87 : v 87 := u2x1 h.g26.c3540 (neg2 b166)
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b43 : v 43 := u9x4 (d20483 v h) (neg2 b87) b126 b198 b19 (neg2 b73) b124 b196 b266
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d21185 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ v 189 ∨ v 20 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u8x0 (d20893 v h) (neg2 b5) b230 b194 b158 b153 b189 (neg2 b6)
  have b7 : ¬ v 7 := u22x0 (d21182 v h) b230 b194 (neg2 b120) b158 b189 (neg2 b29) (neg2 b5) (neg2 b73) b162 b126 b198 b196 b160 b124 b19 (neg2 b6) (neg2 b80) b153 b85 (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b240 : ¬ v 240 := u17x0 (d21183 v h) b239 b237 b7 (neg2 b120) b20 (neg2 b5) (neg2 b73) b162 b126 b198 b196 b160 b124 b19 b89 (neg2 b2)
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  have b50 : v 50 := u5x3 h.g36.c4588 b26 b34 b168 b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21186 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b158 : ¬ v 158 := u8x0 (d21181 v h) b189 b20 (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b34 : v 34 := u9x0 (d21185 v h) b158 b189 b20 (neg2 b6) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b39 : v 39 := u5x1 h.g43.c5964 b23 b163 b199 b235
  have b31 : ¬ v 31 := u4x1 h.g6.c528 (neg2 b29) (neg2 b37) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  exact u6x6 (d18571 v h) (neg2 b80) b250 b214 b13 b31 b178

theorem d21187 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 158 ∨ v 275 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 110 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b34 : ¬ v 34 := u10x1 (d21179 v h) (neg2 b7) (neg2 b158) b20 (neg2 b6) (neg2 b110) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b130 : ¬ v 130 := u2x0 h.g24.c3308 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b28 : v 28 := u11x0 (d21170 v h) b168 b8 (neg2 b7) b130 (neg2 b158) b27 (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b240 : v 240 := u15x0 (d21172 v h) (neg2 b244) (neg2 b28) (neg2 b7) b127 b122 b34 (neg2 b158) b20 b10 (neg2 b29) (neg2 b73) b19 b26 (neg2 b2)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b279 : v 279 := u6x2 (d16919 v h) b4 (neg2 b158) (neg2 b69) b277 b280
  have b208 : v 208 := u2x1 h.g46.c6578 (neg2 b279)
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b45 : v 45 := u5x2 h.g40.c5201 b10 b122 (neg2 b208) (neg2 b244)
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  exact u4x4 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44) (neg2 b45)

theorem d21188 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 7 ∨ ¬ v 156 ∨ ¬ v 158 ∨ v 275 ∨ v 21 ∨ v 10 ∨ v 126 ∨ v 19 ∨ v 27 ∨ v 121 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b50 : v 50 := u5x3 h.g36.c4597 b26 b34 (neg2 b158) b240
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  exact u5x5 h.g40.c5261 b21 b127 b163 b199 (neg2 b244)

theorem d21189 (v : Nat → Prop) (h : Inputs v) : v 274 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 158 ∨ v 275 ∨ v 21 ∨ ¬ v 5 ∨ v 27 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b274 : ¬ v 274 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b36 : ¬ v 36 := u10x1 (d21180 v h) b274 b7 (neg2 b34) (neg2 b158) b21 (neg2 b5) b27 (neg2 b17) (neg2 b2)
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  exact u4x4 (d19566 v h) b7 b36 (neg2 b204) b153

theorem d21190 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : v 189 := u7x0 (d21186 v h) b20 (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b7 : ¬ v 7 := u10x0 (d21187 v h) (neg2 b158) b275 b20 (neg2 b6) (neg2 b110) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b34 : v 34 := u14x0 (d21188 v h) b7 (neg2 b156) (neg2 b158) b275 b21 b10 b126 b19 b27 b121 b26 (neg2 b2) (neg2 b78)
  have b274 : v 274 := u11x0 (d21189 v h) (neg2 b34) b7 (neg2 b158) b275 b21 (neg2 b5) b27 b153 (neg2 b17) (neg2 b2)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b271 : ¬ v 271 := u6x1 (d15085 v h) (neg2 b29) (neg2 b172) (neg2 b3) (neg2 b25) (neg2 b17)
  have b261 : v 261 := u3x2 (d12729 v h) (neg2 b172) b10
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  exact u2x2 (d7544 v h) (neg2 b272) b267

theorem d21191 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 7 ∨ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d12734 v h) (neg2 b271) b266 (neg2 b261)

theorem d21192 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 158 ∨ v 20 ∨ ¬ v 6 ∨ ¬ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b34 : v 34 := u9x0 (d21191 v h) (neg2 b7) b158 b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d21193 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 34 ∨ v 158 ∨ v 20 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b7 : ¬ v 7 := u8x0 (d21192 v h) b158 b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b8 : v 8 := u5x0 h.g38.c4989 b36 b158 b194 b230
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b270 : v 270 := u4x3 (d17377 v h) b132 b271 b272
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d21194 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 158 ∨ v 20 ∨ ¬ v 6 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u8x0 (d21192 v h) b158 b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b36 : v 36 := u9x0 (d21193 v h) b34 b158 b20 (neg2 b6) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  have b240 : ¬ v 240 := u17x0 (d21183 v h) b239 b237 b7 (neg2 b120) b20 (neg2 b5) (neg2 b73) b162 b126 b198 b196 b160 b124 b19 b89 (neg2 b2)
  have b50 : v 50 := u5x3 h.g36.c4588 b26 b34 b168 b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21195 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b158 : ¬ v 158 := u7x0 (d21190 v h) b20 (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b7 : ¬ v 7 := u8x0 (d21192 v h) b158 b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b34 : v 34 := u8x0 (d21194 v h) b158 b20 (neg2 b6) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b270 : v 270 := u4x3 (d17377 v h) b132 b271 b272
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d21196 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u6x0 (d21195 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b75 : ¬ v 75 := u10x1 (d16227 v h) (neg2 b73) b126 b162 b234 b198 b19 b160 b196 b124
  have b29 : v 29 := u5x1 h.g15.c1744 b27 (neg2 b78) b75 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b34 : v 34 := u14x0 (d21188 v h) b7 (neg2 b156) (neg2 b158) b275 b21 b10 b126 b19 b27 b121 b26 (neg2 b2) (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b274 : v 274 := u11x0 (d21189 v h) (neg2 b34) b7 (neg2 b158) b275 b21 (neg2 b5) b27 b153 (neg2 b17) (neg2 b2)
  have b204 : ¬ v 204 := u4x2 (d19566 v h) b7 b36 b153
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b59 : v 59 := u5x4 h.g37.c4774 b27 b132 b168 b204
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d21197 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 120 ∨ v 203 ∨ v 239 ∨ v 201 ∨ v 237 ∨ v 8 ∨ v 7 ∨ ¬ v 20 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 126 ∨ v 198 ∨ v 196 ∨ v 124 ∨ v 19 ∨ v 27 ∨ ¬ v 69 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b120 : v 120 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b44 : ¬ v 44 := u3x0 (d20412 v h) (neg2 b42) (neg2 b20)
  have b266 : v 266 := u9x8 (d20483 v h) (neg2 b87) b126 b198 b19 b43 (neg2 b73) b124 b196
  have b202 : ¬ v 202 := u3x0 h.g29.c3778 (neg2 b87) b44
  have b238 : ¬ v 238 := u3x0 h.g32.c4010 (neg2 b87) b44
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  exact u5x5 h.g37.c4781 b27 b132 (neg2 b163) b204 b240

theorem d21198 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : v 6 := u6x0 (d21168 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b20 : v 20 := u6x0 (d21195 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b158 : ¬ v 158 := u6x0 (d21196 v h) (neg2 b110) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b87 : ¬ v 87 := u19x0 (d21197 v h) (neg2 b120) b203 b239 b201 b237 b8 b7 (neg2 b20) (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 b27 (neg2 b69) (neg2 b2)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b168 : ¬ v 168 := u6x1 (d20951 v h) b28 b166 b85 (neg2 b78) (neg2 b80)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  exact u5x5 (d17383 v h) b26 (neg2 b122) b271 b272 b270

theorem d21199 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b80 : v 80 := u5x0 (d21160 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b110 : ¬ v 110 := u5x0 (d21198 v h) b153 (neg2 b17) (neg2 b2) (neg2 b78)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b158 : ¬ v 158 := u6x4 (d16893 v h) b26 (neg2 b78) b157 b156 b154
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d21202 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 122 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 88 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d21203 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 341 ∨ ¬ v 111 ∨ v 129 ∨ v 6 ∨ ¬ v 158 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b43 : ¬ v 43 := u9x0 (d21202 v h) b122 (neg2 b5) (neg2 b27) (neg2 b88) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b197 : v 197 := u14x6 (d21115 v h) b43 b266 b132 (neg2 b88) b342 b270 b28 b341 b196 b6 (neg2 b79) (neg2 b69) b26
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b71 : ¬ v 71 := u3x1 h.g28.c3741 (neg2 b197) b6
  have b52 : v 52 := u3x2 h.g22.c3182 (neg2 b111) (neg2 b91)
  have b35 : ¬ v 35 := u8x5 (d16575 v h) b72 (neg2 b79) b70 b34 (neg2 b27) b26 b71
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b52)
  have b230 : ¬ v 230 := u5x4 h.g36.c4598 b26 b34 (neg2 b158) b50
  exact u5x5 h.g37.c4769 b6 b35 b43 b51 b230

theorem d21204 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 111 ∨ v 129 ∨ ¬ v 23 ∨ v 6 ∨ ¬ v 158 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b34 : v 34 := u12x0 (d21203 v h) (neg2 b5) (neg2 b7) b341 (neg2 b111) b129 b6 (neg2 b158) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d21205 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 5 ∨ v 13 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 79 ∨ v 274 ∨ v 330 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b252 : ¬ v 252 := u4x2 (d16912 v h) b274 b275 b13
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b41 : ¬ v 41 := u7x0 (d21147 v h) b122 (neg2 b244) (neg2 b88) (neg2 b79) (neg2 b17) (neg2 b78)
  have b67 : ¬ v 67 := u4x1 (d17006 v h) b252 b330 b331
  have b45 : ¬ v 45 := u4x3 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43)
  exact u5x5 h.g17.c2142 b41 b45 b66 b67 (neg2 b88)

theorem d21206 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b330 : ¬ v 330 := u2x0 (d12941 v h) (neg2 b153)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b5 : ¬ v 5 := u11x0 (d21204 v h) (neg2 b7) (neg2 b111) b129 (neg2 b23) b6 (neg2 b158) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b34 : v 34 := u11x0 (d21205 v h) b5 b13 b6 b20 (neg2 b158) (neg2 b79) b274 b330 (neg2 b17) (neg2 b78)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b39 : ¬ v 39 := u3x0 (d20400 v h) (neg2 b23) (neg2 b34)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b84 : ¬ v 84 := u6x0 (d11343 v h) b250 b214 b178 b13 b39
  have b82 : ¬ v 82 := u5x2 h.g17.c2020 b36 b77 b39 b80
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d21207 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b7 : ¬ v 7 := u8x0 (d21206 v h) b6 b20 (neg2 b158) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b252 : ¬ v 252 := u4x2 (d16912 v h) b274 b275 b13
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b343 : v 343 := u5x4 (d17027 v h) b252 (neg2 b79) b341 b342
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  exact u3x3 h.g46.c6518 (neg2 b271) (neg2 b216) b31

theorem d21208 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 168 ∨ v 34 ∨ v 19 ∨ v 27 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b129 : ¬ v 129 := u3x0 h.g24.c3304 (neg2 b78) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b267 : v 267 := u16x0 (d21136 v h) b28 (neg2 b157) b270 b127 (neg2 b5) (neg2 b73) b131 b81 b161 b160 b19 (neg2 b79) b89 (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b59 : v 59 := u5x4 h.g37.c4777 b27 b132 b168 (neg2 b199)
  have b58 : v 58 := u5x4 h.g36.c4593 b26 b34 (neg2 b158) b204
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d21210 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 8 ∨ ¬ v 73 ∨ v 20 ∨ v 80 ∨ ¬ v 3 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b23 : v 23 := u5x3 h.g13.c1487 b20 (neg2 b73) b22 b80
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  exact u4x4 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d21211 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 210 ∨ v 138 ∨ v 8 ∨ ¬ v 7 ∨ v 19 ∨ v 27 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inl z))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b28 : v 28 := u11x0 (d21208 v h) b168 b34 b19 b27 b20 (neg2 b158) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b267 : v 267 := u20x0 (d21133 v h) b313 b210 b20 (neg2 b157) b314 b270 b127 (neg2 b5) (neg2 b73) b131 b81 b19 b27 b21 (neg2 b29) (neg2 b79) b89 (neg2 b2) (neg2 b78)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  exact u6x6 (d16925 v h) (neg2 b240) b20 (neg2 b73) b282 b283 b281

theorem d21212 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 127 ∨ v 35 ∨ v 19 ∨ v 27 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b275 : v 275 := u11x6 (d21145 v h) (neg2 b84) b274 (neg2 b158) b20 b19 b27 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g40.c5263 b21 b127 b163 (neg2 b208) b235

theorem d21214 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 36 ∨ v 35 ∨ ¬ v 73 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 196 ∨ v 160 ∨ v 19 ∨ v 20 ∨ ¬ v 157 ∨ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b126 : v 126 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : v 84 := u2x1 h.g24.c3283 (neg2 b126)
  have b198 : ¬ v 198 := u3x2 (d12328 v h) (neg2 b126) (neg2 b157)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g39.c5070 b20 b36 b163 b199 b235

theorem d21216 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ ¬ v 158 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u7x0 (d21207 v h) b20 (neg2 b158) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b111 : ¬ v 111 := u3x2 (d12735 v h) b106 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b81 : ¬ v 81 := u3x0 (d21157 v h) (neg2 b101) (neg2 b17)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b30 : ¬ v 30 := u8x0 (d21210 v h) b8 (neg2 b73) b20 b80 (neg2 b3) b77 (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3362 (neg2 b79) b30
  have b210 : ¬ v 210 := u3x0 h.g29.c3826 (neg2 b79) b30
  have b34 : v 34 := u13x0 (d21211 v h) b210 b138 b8 (neg2 b7) b19 b27 b20 (neg2 b158) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b126 : ¬ v 126 := u13x0 (d21214 v h) b36 b35 (neg2 b73) b161 b233 b197 b196 b160 b19 b20 (neg2 b157) b89
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b84 : ¬ v 84 := u11x0 (d21212 v h) b127 b35 b19 b27 b20 (neg2 b158) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b131 : ¬ v 131 := u2x0 h.g24.c3316 b84
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b140 : ¬ v 140 := u4x1 (d17136 v h) b81 b139 b138
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b38 : v 38 := u5x2 h.g17.c2026 b36 b77 (neg2 b83) b80
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b22 : ¬ v 22 := u3x1 (d20399 v h) (neg2 b38) (neg2 b34)
  have b267 : v 267 := u20x0 (d21133 v h) b313 b210 b20 (neg2 b157) b314 b270 b127 (neg2 b5) (neg2 b73) b131 b81 b19 b27 b21 (neg2 b29) (neg2 b79) b89 (neg2 b2) (neg2 b78)
  have b23 : v 23 := u5x3 h.g13.c1487 b20 (neg2 b73) b22 b80
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b252 : ¬ v 252 := u6x0 (d16979 v h) b31 b315 (neg2 b78) b314 b313
  exact u5x5 (d17027 v h) b252 (neg2 b79) b341 b342 b343

theorem d21217 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 158 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : v 6 := u7x0 (d21207 v h) b20 (neg2 b158) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b7 : ¬ v 7 := u7x0 (d21216 v h) b20 (neg2 b158) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b84 : ¬ v 84 := u11x0 (d21145 v h) b274 (neg2 b158) b20 b19 b27 b275 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b41 : ¬ v 41 := u7x0 (d21147 v h) b122 (neg2 b244) (neg2 b88) (neg2 b79) (neg2 b17) (neg2 b78)
  have b8 : ¬ v 8 := u11x0 (d21124 v h) b20 b41 b274 (neg2 b158) b127 (neg2 b6) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  exact u3x3 (d12732 v h) b261 b8 (neg2 b168)

theorem d21218 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b20 : v 20 := u6x0 (d21217 v h) (neg2 b158) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b203 : v 203 := u6x2 (d21127 v h) b28 (neg2 b204) (neg2 b79) b89 (neg2 b78)
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b52 : ¬ v 52 := u3x2 (d20411 v h) (neg2 b50) (neg2 b20)
  have b172 : ¬ v 172 := u6x2 (d15085 v h) (neg2 b29) (neg2 b271) (neg2 b3) (neg2 b25) (neg2 b17)
  have b92 : v 92 := u2x1 h.g29.c3780 (neg2 b203)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b167 : ¬ v 167 := u3x0 h.g26.c3554 (neg2 b92) b52
  have b256 : v 256 := u4x0 (d17097 v h) b380 (neg2 b92) b379
  have b53 : v 53 := u5x0 (d17100 v h) (neg2 b244) b380 (neg2 b92) b379
  have b168 : ¬ v 168 := u6x1 (d20892 v h) b28 b167 (neg2 b78) (neg2 b79) b85
  have b15 : v 15 := u4x3 (d16909 v h) b274 b275 (neg2 b256)
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b56 : ¬ v 56 := u4x3 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b50)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b32 : v 32 := u5x0 h.g44.c6323 b132 b168 b56 (neg2 b256)
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b280 : v 280 := u5x4 (d16915 v h) b172 b279 (neg2 b69) b277
  exact u3x3 h.g46.c6593 (neg2 b280) (neg2 b256) b16

theorem d21219 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 20 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b158 : ¬ v 158 := u5x0 (d21218 v h) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b39 : v 39 := u6x5 (d11343 v h) (neg2 b84) b250 b214 b178 b13
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b34 : ¬ v 34 := u3x2 (d20400 v h) (neg2 b39) (neg2 b23)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21220 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b158 : ¬ v 158 := u5x0 (d21218 v h) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b6 : v 6 := u6x0 (d21219 v h) b20 b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b16 : ¬ v 16 := u6x0 (d21151 v h) (neg2 b5) (neg2 b6) (neg2 b79) (neg2 b3) (neg2 b78)
  have b34 : v 34 := u9x0 (d21159 v h) b158 (neg2 b84) b16 (neg2 b73) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b244 : ¬ v 244 := u18x0 (d21153 v h) b158 b20 b16 (neg2 b5) (neg2 b73) b161 b233 b197 b125 b196 b160 b124 b19 (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b275 : v 275 := u3x2 (d16908 v h) b244 b274
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b127 : v 127 := u5x1 h.g40.c5263 b21 b163 (neg2 b208) b235
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b126 : v 126 := u6x5 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b167 : v 167 := u6x2 (d20892 v h) b28 (neg2 b168) (neg2 b78) (neg2 b79) b85
  have b88 : v 88 := u2x1 h.g26.c3548 (neg2 b167)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  have b43 : v 43 := u3x2 h.g24.c3288 (neg2 b126) (neg2 b88)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d21221 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ ¬ v 84 ∨ v 158 ∨ ¬ v 29 ∨ v 192 ∨ v 228 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21222 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 7 ∨ v 28 ∨ ¬ v 122 ∨ ¬ v 79 ∨ ¬ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b204 : ¬ v 204 := u6x1 (d21127 v h) b28 b203 (neg2 b79) b89 (neg2 b78)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b168 : ¬ v 168 := u6x1 (d20892 v h) b28 b167 (neg2 b78) (neg2 b79) b85
  exact u5x5 h.g36.c4555 b26 (neg2 b122) b168 b204 b240

theorem d21223 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b72 : ¬ v 72 := u4x0 (d21107 v h) (neg2 b79) (neg2 b17) (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1665 b26 (neg2 b78) (neg2 b79) b72
  have b158 : ¬ v 158 := u5x0 (d21218 v h) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b20 : v 20 := u5x0 (d21220 v h) b80 (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b36 : v 36 := u7x0 (d21222 v h) b7 b28 (neg2 b122) (neg2 b79) (neg2 b17) (neg2 b78)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b6 : v 6 := u9x1 (d21221 v h) b34 (neg2 b84) b158 (neg2 b29) b192 b228 (neg2 b17) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b16 : v 16 := u9x3 (d21159 v h) b34 b158 (neg2 b84) (neg2 b73) (neg2 b79) (neg2 b17) (neg2 b2) (neg2 b78)
  exact u6x6 (d21151 v h) (neg2 b16) (neg2 b5) (neg2 b6) (neg2 b79) (neg2 b3) (neg2 b78)

theorem d21224 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b358 : ¬ v 358 := u2x0 (d12940 v h) (neg2 b153)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b66 : ¬ v 66 := u4x1 (d21025 v h) (neg2 b110) (neg2 b74) (neg2 b2)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g36.c4540 b26 b132 (neg2 b158) b240
  have b359 : ¬ v 359 := u3x0 h.g53.c7245 (neg2 b204) b7
  have b202 : v 202 := u5x4 (d17233 v h) b7 b203 b201 (neg2 b204)
  have b49 : ¬ v 49 := u3x0 (d20383 v h) (neg2 b17) (neg2 b50)
  have b91 : v 91 := u2x1 h.g29.c3772 (neg2 b202)
  have b44 : v 44 := u3x2 h.g29.c3778 (neg2 b202) (neg2 b87)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  have b53 : v 53 := u5x0 (d17050 v h) (neg2 b244) (neg2 b91) b351 b352
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b42 : ¬ v 42 := u3x1 (d20412 v h) (neg2 b44) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b43 : v 43 := u5x2 h.g36.c4709 b6 b122 b194 b230
  exact u4x4 h.g6.c547 (neg2 b27) (neg2 b29) (neg2 b43) (neg2 b45)

theorem d21225 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 28 ∨ v 168 ∨ v 127 ∨ v 122 ∨ v 34 ∨ ¬ v 7 ∨ v 20 ∨ ¬ v 73 ∨ v 19 ∨ v 10 ∨ ¬ v 29 ∨ ¬ v 158 ∨ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b204 : v 204 := u5x3 h.g36.c4582 b26 b34 b168 b240
  have b244 : ¬ v 244 := u15x1 (d21172 v h) b240 (neg2 b28) (neg2 b7) b127 b122 b34 (neg2 b158) b20 b10 (neg2 b29) (neg2 b73) b19 b26 (neg2 b2)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

theorem d21226 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u5x0 (d21224 v h) (neg2 b158) (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b34 : ¬ v 34 := u10x1 (d21179 v h) (neg2 b7) (neg2 b158) b20 (neg2 b6) (neg2 b110) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  have b130 : ¬ v 130 := u2x0 h.g24.c3308 b83
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b28 : v 28 := u11x0 (d21170 v h) b168 b8 (neg2 b7) b130 (neg2 b158) b27 (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b9 : ¬ v 9 := u4x1 h.g0.c75 (neg2 b7) (neg2 b28) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b240 : v 240 := u15x0 (d21225 v h) (neg2 b28) b168 b127 b122 b34 (neg2 b7) b20 (neg2 b73) b19 b10 (neg2 b29) (neg2 b158) b26 (neg2 b2)
  have b283 : v 283 := u6x4 (d16925 v h) (neg2 b240) b20 (neg2 b73) b282 b281
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b199 : ¬ v 199 := u3x1 h.g47.c6614 (neg2 b283) b19
  have b204 : ¬ v 204 := u3x1 h.g47.c6615 (neg2 b283) b20
  have b279 : v 279 := u6x2 (d16919 v h) b4 (neg2 b158) (neg2 b69) b277 b280
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b45 : ¬ v 45 := u4x3 h.g6.c551 (neg2 b28) (neg2 b29) (neg2 b44)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d21227 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : v 6 := u5x0 (d21224 v h) (neg2 b158) (neg2 b17) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u3x1 h.g25.c3476 (neg2 b156) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b153 : v 153 := u4x0 (d21199 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u4x0 (d21174 v h) b7 b270 b21
  have b34 : v 34 := u14x0 (d21188 v h) b7 (neg2 b156) (neg2 b158) b275 b21 b10 b126 b19 b27 b121 b26 (neg2 b2) (neg2 b78)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b36 : ¬ v 36 := u10x1 (d21180 v h) b274 b7 (neg2 b34) (neg2 b158) b21 (neg2 b5) b27 (neg2 b17) (neg2 b2)
  have b204 : v 204 := u5x3 h.g35.c4537 b26 b132 (neg2 b158) b240
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b168 : ¬ v 168 := u4x3 (d19564 v h) b7 b36 (neg2 b204)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  exact u5x5 h.g37.c4778 b27 b132 b168 b51 b240

theorem d21228 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 78 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b7 : v 7 := u5x0 (d21227 v h) (neg2 b158) (neg2 b17) (neg2 b2) (neg2 b78)
  have b20 : ¬ v 20 := u5x2 (d20465 v h) (neg2 b7) (neg2 b78) (neg2 b25) (neg2 b17)
  exact u6x6 (d21226 v h) (neg2 b7) b20 (neg2 b158) (neg2 b17) (neg2 b2) (neg2 b78)

theorem d21229 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 230 ∨ v 194 ∨ ¬ v 29 ∨ v 158 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b25) (neg2 b28)
  have b36 : ¬ v 36 := u4x2 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b37)
  exact u5x5 h.g38.c4989 b8 b36 b158 b194 b230

theorem d21230 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u4x0 (d21228 v h) (neg2 b17) (neg2 b78) (neg2 b2)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b79 : ¬ v 79 := u3x1 h.g23.c3246 (neg2 b120) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x2 (d20572 v h) (neg2 b101) b106
  have b7 : ¬ v 7 := u8x0 (d21192 v h) b158 b20 (neg2 b6) (neg2 b80) (neg2 b17) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b28 : ¬ v 28 := u6x0 (d21229 v h) b230 b194 (neg2 b29) b158 (neg2 b3)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  have b240 : ¬ v 240 := u17x0 (d21183 v h) b239 b237 b7 (neg2 b120) b20 (neg2 b5) (neg2 b73) b162 b126 b198 b196 b160 b124 b19 b89 (neg2 b2)
  have b50 : v 50 := u5x3 h.g36.c4588 b26 b34 b168 b240
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d21231 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b158 : ¬ v 158 := u4x0 (d21228 v h) (neg2 b17) (neg2 b78) (neg2 b2)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b79 : ¬ v 79 := u3x1 h.g23.c3246 (neg2 b120) b26
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b6 : v 6 := u3x2 (d20572 v h) (neg2 b101) b106
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b34 : v 34 := u5x0 (d21230 v h) b20 (neg2 b17) (neg2 b2) (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b199 : ¬ v 199 := u5x2 (d17225 v h) b89 b196 b198 b197
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b37 : v 37 := u5x1 h.g40.c5314 b21 b163 b199 b235
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  have b28 : ¬ v 28 := u4x0 h.g6.c523 (neg2 b29) (neg2 b36) (neg2 b37)
  have b270 : v 270 := u5x4 (d17383 v h) b26 (neg2 b122) b271 b272
  have b168 : ¬ v 168 := u15x0 (d21184 v h) b28 (neg2 b120) b20 (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 (neg2 b80) b85 (neg2 b2) (neg2 b78)
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d21232 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ ¬ v 29 ∨ ¬ v 83 ∨ v 158 ∨ v 229 ∨ v 193 ∨ v 190 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b226 : ¬ v 226 := u2x0 (d20683 v h) (neg2 b101)
  have b192 : ¬ v 192 := u3x0 h.g28.c3711 (neg2 b83) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b194 : ¬ v 194 := u6x2 (d16900 v h) b26 (neg2 b78) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16907 v h) b26 (neg2 b78) b226 b228 b229
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d21233 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 7 ∨ v 28 ∨ ¬ v 122 ∨ ¬ v 80 ∨ v 85 ∨ v 26 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b166 : ¬ v 166 := u3x0 h.g26.c3545 (neg2 b83) b36
  have b202 : ¬ v 202 := u3x0 h.g29.c3777 (neg2 b83) b36
  have b238 : ¬ v 238 := u3x0 h.g32.c4009 (neg2 b83) b36
  have b168 : ¬ v 168 := u6x1 (d20951 v h) b28 b166 b85 (neg2 b78) (neg2 b80)
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g36.c4555 b26 (neg2 b122) b168 b204 b240

theorem d21234 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 (d20468 v h) (neg2 b101) (neg2 b17)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b4 : ¬ v 4 := u3x2 (d20386 v h) (neg2 b17) (neg2 b3)
  have b85 : ¬ v 85 := u3x0 (d21108 v h) (neg2 b101) (neg2 b17)
  have b80 : v 80 := u4x0 (d21223 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b158 : ¬ v 158 := u4x0 (d21228 v h) (neg2 b17) (neg2 b78) (neg2 b2)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b71 : ¬ v 71 := u3x1 h.g23.c3244 (neg2 b120) b4
  have b29 : v 29 := u5x1 h.g14.c1663 b26 (neg2 b78) b71 (neg2 b80)
  have b20 : v 20 := u4x0 (d21231 v h) (neg2 b17) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b7 : ¬ v 7 := u5x0 (d20465 v h) (neg2 b78) (neg2 b20) (neg2 b25) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b36 : v 36 := u8x0 (d21233 v h) b7 b28 (neg2 b122) (neg2 b80) b85 b26 (neg2 b78)
  have b34 : ¬ v 34 := u3x2 (d20414 v h) (neg2 b36) (neg2 b20)
  have b6 : v 6 := u10x1 (d21232 v h) b34 (neg2 b29) (neg2 b83) b158 b229 b193 b190 b26 (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b87 : ¬ v 87 := u19x0 (d21197 v h) (neg2 b120) b203 b239 b201 b237 b8 b7 (neg2 b20) (neg2 b5) (neg2 b73) b126 b198 b196 b124 b19 b27 (neg2 b69) (neg2 b2)
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b168 : ¬ v 168 := u6x1 (d20951 v h) b28 b166 b85 (neg2 b78) (neg2 b80)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : ¬ v 271 := u3x0 (d12734 v h) b266 (neg2 b261)
  exact u5x5 (d17383 v h) b26 (neg2 b122) b271 b272 b270

theorem d21235 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 34 ∨ v 6 ∨ ¬ v 26 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b3 : ¬ v 3 := u4x0 h.g2.c230 (neg2 b14) (neg2 b25) (neg2 b31)
  have b4 : ¬ v 4 := u4x0 h.g2.c236 (neg2 b14) (neg2 b26) (neg2 b31)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b32 : ¬ v 32 := u6x0 (d18840 v h) (neg2 b31) (neg2 b26) (neg2 b2) b189 b153
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b12 : ¬ v 12 := u4x0 h.g3.c278 (neg2 b14) (neg2 b38) (neg2 b39)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  have b127 : v 127 := u5x1 h.g43.c5916 b23 b163 b55 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b43 : v 43 := u5x2 h.g37.c4739 b6 (neg2 b127) (neg2 b199) b230
  have b256 : ¬ v 256 := u6x0 (d16981 v h) b32 b315 (neg2 b78) b314 b313
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b374 : v 374 := u4x2 (d17083 v h) b256 (neg2 b84) b373
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b35 : v 35 := u3x2 h.g55.c7368 (neg2 b374) (neg2 b199)
  exact u4x4 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43) (neg2 b46)

theorem d21237 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b153 : v 153 := u6x2 (d20629 v h) (neg2 b26) b189 (neg2 b27) (neg2 b29) (neg2 b2)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b274 : ¬ v 274 := u2x0 (d12943 v h) (neg2 b153)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b244 : ¬ v 244 := u9x3 (d21098 v h) b21 b310 b338 b339 b311 b337 b309 b73
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d21238 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b21 : ¬ v 21 := u3x2 (d20403 v h) (neg2 b26) (neg2 b29)
  have b266 : v 266 := u6x0 (d21237 v h) (neg2 b29) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b189 : v 189 := u6x1 (d20629 v h) (neg2 b26) b153 (neg2 b27) (neg2 b29) (neg2 b2)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u12x12 (d9773 v h) b21 (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5

theorem d21239 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 261 ∨ ¬ v 7 ∨ v 19 ∨ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b235 : ¬ v 235 := u8x5 (d9385 v h) b17 b19 b310 b338 b366 (neg2 b199) b5
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  have b11 : ¬ v 11 := u4x1 h.g1.c160 (neg2 b7) (neg2 b52) (neg2 b54)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

theorem d21240 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 163 ∨ ¬ v 7 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b4 : ¬ v 4 := u6x2 (d19454 v h) (neg2 b14) b189 (neg2 b2) (neg2 b10) b153
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b11 : ¬ v 11 := u4x1 h.g1.c160 (neg2 b7) (neg2 b52) (neg2 b54)
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d21241 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 3 ∨ ¬ v 199 ∨ v 19 ∨ v 5 ∨ v 6 ∨ v 20 ∨ v 80 ∨ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b77 : v 77 := u5x1 h.g13.c1448 b20 (neg2 b74) (neg2 b75) b80
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b179 : ¬ v 179 := u3x0 h.g27.c3629 (neg2 b92) b55
  have b251 : ¬ v 251 := u3x0 h.g33.c4094 (neg2 b92) b55
  have b180 : ¬ v 180 := u5x2 (d17203 v h) (neg2 b77) b31 b178 b179
  have b252 : ¬ v 252 := u5x2 (d17306 v h) (neg2 b77) b31 b251 b250
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d21243 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 8 ∨ ¬ v 3 ∨ v 163 ∨ v 127 ∨ v 20 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d21244 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 4 ∨ v 311 ∨ v 275 ∨ v 279 ∨ v 19 ∨ v 5 ∨ v 6 ∨ ¬ v 158 ∨ v 309 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b274 : v 274 := u4x0 (d16911 v h) b275 b5 (neg2 b235)
  have b310 : v 310 := u6x2 (d16975 v h) b19 (neg2 b235) (neg2 b74) b311 b309
  have b277 : v 277 := u6x4 (d16919 v h) b4 (neg2 b158) b279 (neg2 b69) b280
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b136 : v 136 := u2x1 h.g46.c6562 (neg2 b277)
  have b21 : v 21 := u3x2 h.g49.c6840 (neg2 b310) (neg2 b172)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  exact u3x3 (d20390 v h) (neg2 b21) (neg2 b2) (neg2 b9)

theorem d21245 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 7 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b168 : ¬ v 168 := u9x0 (d21239 v h) b261 (neg2 b7) b19 b5 b6 (neg2 b26) b20 b17
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b3 : v 3 := u10x0 (d21240 v h) b163 (neg2 b7) (neg2 b27) b6 (neg2 b26) b20 (neg2 b158) b17 (neg2 b2)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : ¬ v 70 := u10x0 (d21241 v h) (neg2 b3) (neg2 b199) b19 b5 b6 b20 b80 b17 (neg2 b78)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : ¬ v 81 := u4x0 (d20238 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b235 : ¬ v 235 := u13x0 (d21244 v h) (neg2 b74) (neg2 b69) b4 b311 b275 b279 b19 b5 b6 (neg2 b158) b309 (neg2 b2)
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b8 : ¬ v 8 := u7x1 (d21243 v h) b235 (neg2 b3) b163 b127 b20 b17
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b240 : ¬ v 240 := u6x2 (d17286 v h) b8 (neg2 b69) b239 b238 b237
  have b272 : v 272 := u9x2 (d21129 v h) b28 b203 b270 b131 b81 (neg2 b79) b89 (neg2 b78)
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d21246 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 261 ∨ v 19 ∨ v 5 ∨ v 6 ∨ v 20 ∨ v 80 ∨ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : ¬ v 76 := u7x6 (d17516 v h) b19 b5 b160 b124 b196 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b77 : v 77 := u5x1 h.g13.c1448 b20 (neg2 b74) (neg2 b75) b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b162 : v 162 := u5x3 (d17168 v h) b5 (neg2 b163) b161 b160
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b216 : ¬ v 216 := u5x2 (d17259 v h) (neg2 b77) b31 b214 b215
  have b252 : ¬ v 252 := u5x2 (d17306 v h) (neg2 b77) b31 b251 b250
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d21247 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 8 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 163 ∨ v 277 ∨ ¬ v 7 ∨ v 19 ∨ v 5 ∨ v 6 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b280 : v 280 := u6x5 (d16916 v h) b6 (neg2 b163) b279 (neg2 b69) b277
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b11 : v 11 := u6x0 (d18335 v h) b311 b275 b310 b274 (neg2 b74)
  have b12 : v 12 := u3x2 h.g46.c6591 (neg2 b280) (neg2 b248)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d21248 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 199 ∨ ¬ v 8 ∨ ¬ v 3 ∨ v 127 ∨ v 20 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41) (neg2 b44)

theorem d21249 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 163 ∨ v 277 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 7 ∨ v 19 ∨ v 5 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b199 : ¬ v 199 := u11x0 (d21247 v h) (neg2 b8) (neg2 b74) (neg2 b69) (neg2 b163) b277 (neg2 b7) b19 b5 b6 b309
  have b235 : v 235 := u7x0 (d21248 v h) b199 (neg2 b8) (neg2 b3) b127 b20 b17
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b275 : v 275 := u4x1 (d16911 v h) b274 b5 (neg2 b235)
  have b311 : v 311 := u6x4 (d16975 v h) b19 (neg2 b235) b310 (neg2 b74) b309
  have b279 : v 279 := u6x2 (d16919 v h) b4 (neg2 b158) (neg2 b69) b277 b280
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b12 : v 12 := u3x2 h.g46.c6583 (neg2 b279) (neg2 b212)
  exact u4x4 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8) (neg2 b12)

theorem d21250 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b261 : v 261 := u10x0 (d21245 v h) (neg2 b7) (neg2 b27) b6 (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b70 : ¬ v 70 := u9x0 (d21246 v h) (neg2 b261) b19 b5 b6 b20 b80 b17 (neg2 b78)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b8 : ¬ v 8 := u14x0 (d21249 v h) (neg2 b74) (neg2 b69) (neg2 b163) b277 b4 (neg2 b3) (neg2 b7) b19 b5 b6 b20 (neg2 b158) b17
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b203 : v 203 := u6x2 (d17237 v h) b8 (neg2 b69) b201 (neg2 b204) b202
  exact u3x3 h.g29.c3783 (neg2 b203) (neg2 b76) b20

theorem d21251 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 204 ∨ ¬ v 199 ∨ v 189 ∨ v 7 ∨ v 19 ∨ v 5 ∨ ¬ v 27 ∨ v 6 ∨ v 20 ∨ v 112 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b36 : v 36 := u6x1 (d16825 v h) b204 b3 b7 b307 b189
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d21252 (v : Nat → Prop) (h : Inputs v) : v 261 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : ¬ v 261 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b7 : ¬ v 7 := u9x0 (d21250 v h) (neg2 b27) b6 (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b3 : v 3 := u12x0 (d21251 v h) b204 (neg2 b199) b189 b7 b19 b5 (neg2 b27) b6 b20 b112 b73
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b70 : ¬ v 70 := u10x0 (d21241 v h) (neg2 b3) (neg2 b199) b19 b5 b6 b20 b80 b17 (neg2 b78)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b235 : ¬ v 235 := u13x0 (d21244 v h) (neg2 b74) (neg2 b69) b4 b311 b275 b279 b19 b5 b6 (neg2 b158) b309 (neg2 b2)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b8 : ¬ v 8 := u7x1 (d21243 v h) b235 (neg2 b3) b163 b127 b20 b17
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b28 : ¬ v 28 := u4x1 h.g6.c563 (neg2 b25) (neg2 b49) (neg2 b52)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b272 : v 272 := u4x2 (d17377 v h) b132 b271 b270
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u2x2 h.g46.c6520 (neg2 b272) b240

theorem d21253 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b7 : ¬ v 7 := u9x0 (d21250 v h) (neg2 b27) b6 (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b261 : v 261 := u9x0 (d21252 v h) (neg2 b27) b6 (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b70 : ¬ v 70 := u9x0 (d21246 v h) (neg2 b261) b19 b5 b6 b20 b80 b17 (neg2 b78)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b11 : v 11 := u6x0 (d18335 v h) b311 b275 b310 b274 (neg2 b74)
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b22 : v 22 := u6x1 (d17074 v h) (neg2 b248) b367 b365 (neg2 b76) b366
  exact u3x3 (d20398 v h) (neg2 b11) (neg2 b22) (neg2 b2)

theorem d21254 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 34 ∨ v 27 ∨ v 6 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21255 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 36 ∨ v 35 ∨ v 19 ∨ ¬ v 3 ∨ v 81 ∨ v 27 ∨ v 6 ∨ v 20 ∨ v 80 ∨ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b235 : ¬ v 235 := u6x5 (d8901 v h) (neg2 b199) b27 b81 b36 b35
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b52 : v 52 := u5x3 h.g39.c5076 b20 b36 b163 b235
  have b8 : ¬ v 8 := u4x1 h.g3.c311 (neg2 b3) (neg2 b49) (neg2 b52)
  have b77 : v 77 := u5x1 h.g11.c1201 b8 (neg2 b70) b79 b80
  have b76 : ¬ v 76 := u7x6 (d18019 v h) b19 b27 (neg2 b77) (neg2 b199) b196 (neg2 b75)
  have b31 : v 31 := u5x3 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d21256 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b3 : v 3 := u7x0 (d21254 v h) (neg2 b34) b27 b6 (neg2 b26) (neg2 b2) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b31 : ¬ v 31 := u8x0 (d19899 v h) (neg2 b84) (neg2 b2) (neg2 b34) (neg2 b26) (neg2 b3) (neg2 b25) (neg2 b70)
  have b77 : ¬ v 77 := u6x0 (d17172 v h) b27 (neg2 b163) b161 b162 b160
  have b76 : v 76 := u5x4 h.g14.c1695 b27 b73 (neg2 b78) b31
  have b189 : v 189 := u7x2 (d21132 v h) (neg2 b34) b20 b80 b153 b77 (neg2 b2)
  exact u4x4 (d17918 v h) b33 (neg2 b189) (neg2 b76) b17

theorem d21257 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u7x0 (d21254 v h) (neg2 b34) b27 b6 (neg2 b26) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b163 : ¬ v 163 := u10x0 (d21256 v h) (neg2 b5) (neg2 b34) b27 b6 (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b36 : v 36 := u12x1 (d21255 v h) b163 b35 b19 (neg2 b3) b81 b27 b6 b20 b80 b17 (neg2 b78)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b7 : ¬ v 7 := u4x1 h.g1.c93 (neg2 b2) (neg2 b34) (neg2 b36)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b74 : ¬ v 74 := u3x1 h.g22.c3171 (neg2 b110) b20
  have b77 : v 77 := u5x1 h.g13.c1454 b20 b22 b79 b80
  have b76 : v 76 := u6x2 (d18037 v h) (neg2 b25) b74 b6 b17 (neg2 b3)
  exact u7x7 (d18019 v h) b19 b27 (neg2 b77) (neg2 b199) b196 (neg2 b75) (neg2 b76)

theorem d21258 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : ¬ v 27 := u8x0 (d21253 v h) b6 (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b34 : v 34 := u7x1 (d21235 v h) b27 b6 (neg2 b26) (neg2 b158) (neg2 b2) (neg2 b78)
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b3 : v 3 := u7x0 (d21254 v h) (neg2 b34) b27 b6 (neg2 b26) (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u9x0 (d21257 v h) (neg2 b34) b27 b6 (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b76 : ¬ v 76 := u7x6 (d20546 v h) b5 (neg2 b34) b160 b124 b196 b106
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d21259 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 161 ∨ v 197 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 196 ∨ v 160 ∨ v 27 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d21260 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 13 ∨ v 188 ∨ v 68 ∨ ¬ v 70 ∨ v 187 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d21261 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 13 ∨ v 76 ∨ v 68 ∨ ¬ v 84 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 75 ∨ v 196 ∨ v 160 ∨ v 27 ∨ ¬ v 6 ∨ v 20 ∨ v 80 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b77 : v 77 := u7x5 (d18720 v h) b79 b80 (neg2 b5) (neg2 b6) b27 (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b35 : v 35 := u9x0 (d21259 v h) b161 b197 (neg2 b77) (neg2 b84) b196 b160 b27 b17
  have b3 : v 3 := u9x0 (d21260 v h) (neg2 b35) (neg2 b5) b13 b188 b68 (neg2 b70) b187 (neg2 b6)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b21 : v 21 := u5x1 h.g13.c1502 b20 (neg2 b74) (neg2 b75) b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d21262 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b5 : ¬ v 5 := u16x0 (d21261 v h) b13 b76 b68 (neg2 b84) (neg2 b70) b79 (neg2 b75) b196 b160 b27 (neg2 b6) b20 b80 b17 (neg2 b2)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b66 : ¬ v 66 := u4x1 (d7886 v h) b76 b13 b5
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b21 : v 21 := u5x1 h.g12.c1337 b17 (neg2 b74) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b77 : v 77 := u5x1 h.g13.c1448 b20 (neg2 b74) (neg2 b75) b80
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b32 : ¬ v 32 := u6x0 (d18840 v h) (neg2 b31) (neg2 b26) (neg2 b2) b189 b153
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b239 : ¬ v 239 := u3x0 h.g32.c4017 (neg2 b84) b36
  have b167 : ¬ v 167 := u3x0 h.g26.c3553 (neg2 b84) b36
  have b204 : ¬ v 204 := u6x4 (d17235 v h) (neg2 b77) b28 b203 b201 b202
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b168 : ¬ v 168 := u6x2 (d17178 v h) (neg2 b77) b28 b167 b165 b166
  have b38 : v 38 := u5x1 h.g42.c5720 b30 b168 b204 b240
  have b40 : v 40 := u5x1 h.g45.c6370 b32 b168 b204 b240
  have b24 : ¬ v 24 := u4x1 h.g5.c417 (neg2 b21) (neg2 b37) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c111 (neg2 b11) (neg2 b38) (neg2 b40)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d21263 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b116 : ¬ v 116 := u8x0 (d21262 v h) b27 (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b3 : v 3 := u3x0 (d17105 v h) b116 b115
  have b74 : ¬ v 74 := u4x2 (d17107 v h) b116 b115 b17
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b76 : v 76 := u6x3 (d17857 v h) (neg2 b25) b74 (neg2 b6) b17 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  exact u6x6 (d20799 v h) (neg2 b107) b116 b17 b153 b189 (neg2 b2)

theorem d21264 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 33 ∨ v 189 ∨ ¬ v 267 ∨ v 82 ∨ v 4 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b75 : ¬ v 75 := u4x1 (d20548 v h) b17 b3 (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b66 : ¬ v 66 := u4x0 (d16322 v h) b116 b5 b17
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  exact u3x3 h.g48.c6823 (neg2 b308) (neg2 b244) b10

theorem d21265 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 33 ∨ v 163 ∨ ¬ v 7 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b66 : v 66 := u7x1 (d8760 v h) b68 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b235 : ¬ v 235 := u5x1 (d16961 v h) b5 (neg2 b66) b302 b303
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  exact u4x4 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52) (neg2 b53)

theorem d21266 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 74 ∨ v 311 ∨ v 275 ∨ v 189 ∨ v 19 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ v 309 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b274 : v 274 := u4x0 (d16911 v h) b275 b5 (neg2 b235)
  have b310 : v 310 := u6x2 (d16975 v h) b19 (neg2 b235) (neg2 b74) b311 b309
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  exact u5x5 (d19442 v h) (neg2 b6) (neg2 b12) b189 (neg2 b10) b3

theorem d21267 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 51 ∨ ¬ v 52 ∨ v 76 ∨ ¬ v 7 ∨ v 5 ∨ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b54 : v 54 := u5x2 h.g19.c2592 b51 b73 b75 b76
  exact u4x4 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52) (neg2 b54)

theorem d21268 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 7 ∨ v 82 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b76 : ¬ v 76 := u12x0 (d21264 v h) b33 b189 (neg2 b267) b82 b4 b5 b3 (neg2 b6) (neg2 b158) b17 (neg2 b2)
  have b106 : v 106 := u10x0 (d21265 v h) b33 b163 (neg2 b7) b5 b3 (neg2 b6) b20 b17 (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b235 : ¬ v 235 := u10x0 (d21266 v h) (neg2 b74) b311 b275 b189 b19 b5 b3 (neg2 b6) b309
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b75 : v 75 := u7x0 (d21267 v h) b51 (neg2 b52) b76 (neg2 b7) b5 b73
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u5x1 h.g13.c1502 b20 (neg2 b74) (neg2 b75) b80
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b11 : v 11 := u4x2 (d7892 v h) b76 (neg2 b67) b5
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b54 : ¬ v 54 := u4x3 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d21269 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 274 ∨ v 29 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b208 : ¬ v 208 := u5x2 (d17247 v h) b29 (neg2 b78) b207 b206
  have b244 : ¬ v 244 := u5x2 (d17295 v h) b29 (neg2 b78) b243 b242
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  exact u3x3 (d16908 v h) b244 b274 b275

theorem d21270 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 66 ∨ v 196 ∨ ¬ v 74 ∨ ¬ v 163 ∨ ¬ v 7 ∨ v 19 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b75 : ¬ v 75 := u4x1 (d20548 v h) b17 b3 (neg2 b76)
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b35 : v 35 := u3x2 h.g26.c3512 (neg2 b161) (neg2 b83)
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b11 : v 11 := u4x1 (d7890 v h) b75 b5 (neg2 b68)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d21273 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 32 ∨ ¬ v 35 ∨ v 189 ∨ v 81 ∨ ¬ v 74 ∨ ¬ v 7 ∨ v 3 ∨ ¬ v 6 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b23 : v 23 := u5x3 h.g13.c1505 b20 b21 (neg2 b74) b80
  have b79 : v 79 := u5x3 h.g13.c1499 b20 b21 (neg2 b74) b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b77 : ¬ v 77 := u5x1 (d18240 v h) b32 (neg2 b78) (neg2 b79) b81
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b14 : v 14 := u5x3 h.g11.c1216 b8 b77 b12 b80
  exact u4x4 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35) (neg2 b39)

theorem d21274 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 10 ∨ ¬ v 35 ∨ v 189 ∨ v 214 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u3x2 (d20408 v h) (neg2 b26) (neg2 b23)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d21275 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 35 ∨ v 189 ∨ ¬ v 7 ∨ v 153 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b7) (neg2 b8) (neg2 b14)
  exact u4x4 (d19536 v h) b13 b39 b189 b153

theorem d21276 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 214 ∨ v 81 ∨ ¬ v 74 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b27 : v 27 := u7x0 (d21263 v h) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b10 : ¬ v 10 := u13x0 (d21273 v h) b32 (neg2 b35) b189 b81 (neg2 b74) (neg2 b7) b3 (neg2 b6) b20 b80 (neg2 b2) (neg2 b78)
  have b23 : ¬ v 23 := u10x0 (d21274 v h) b10 (neg2 b35) b189 b214 b3 (neg2 b6) (neg2 b26) (neg2 b2) (neg2 b78)
  have b77 : v 77 := u5x1 h.g13.c1451 b20 (neg2 b74) b23 b80
  have b79 : ¬ v 79 := u5x3 (d18240 v h) b32 (neg2 b77) (neg2 b78) b81
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b14 : ¬ v 14 := u7x0 (d21275 v h) (neg2 b8) (neg2 b35) b189 (neg2 b7) b153 (neg2 b6)
  have b16 : v 16 := u5x4 h.g10.c1101 b3 b10 (neg2 b70) b14
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c22 (neg2 b7) (neg2 b8) (neg2 b16)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21277 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 163 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : v 27 := u7x0 (d21263 v h) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b106 : v 106 := u8x0 (d21269 v h) b274 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b76 : ¬ v 76 := u13x0 (d21270 v h) b66 b196 (neg2 b74) (neg2 b163) (neg2 b7) b19 b5 (neg2 b27) (neg2 b6) b20 b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b189 : v 189 := u11x0 (d21276 v h) b214 b81 (neg2 b74) (neg2 b7) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b235 : ¬ v 235 := u6x5 (d10590 v h) b19 (neg2 b189) b5 (neg2 b163) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b41 : v 41 := u4x2 (d8014 v h) b17 b235 (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b199 : v 199 := u5x3 h.g39.c5034 b20 b127 b44 b235
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  exact u4x4 (d19484 v h) b35 b5 (neg2 b163) (neg2 b199)

theorem d21278 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 81 ∨ ¬ v 78 ∨ ¬ v 74 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b214 : v 214 := u11x1 (d21276 v h) b189 b81 (neg2 b74) (neg2 b7) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b23 : v 23 := u3x2 h.g30.c3850 (neg2 b214) (neg2 b74)
  have b31 : v 31 := u3x2 h.g30.c3851 (neg2 b214) (neg2 b78)
  exact u3x3 (d20408 v h) (neg2 b26) (neg2 b23) (neg2 b31)

theorem d21279 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 82 ∨ ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u7x0 (d21258 v h) (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u7x0 (d21263 v h) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b163 : v 163 := u11x0 (d21268 v h) (neg2 b7) b82 (neg2 b27) (neg2 b6) (neg2 b26) b20 b80 (neg2 b158) b17 (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b106 : v 106 := u8x0 (d21269 v h) b274 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b76 : ¬ v 76 := u13x0 (d21270 v h) b66 b196 (neg2 b74) (neg2 b163) (neg2 b7) b19 b5 (neg2 b27) (neg2 b6) b20 b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b75 : v 75 := u9x0 (d21277 v h) (neg2 b163) (neg2 b7) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  exact u10x10 (d21278 v h) b189 b81 (neg2 b78) (neg2 b74) (neg2 b7) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2)

theorem d21280 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 7 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 20 ∨ v 112 ∨ v 73 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b68 : ¬ v 68 := u7x1 (d16844 v h) b7 (neg2 b78) b238 b202 b28 b166
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b66 : v 66 := u7x1 (d8760 v h) b68 b67 b3 (neg2 b6) b33 (neg2 b35)
  exact u3x3 h.g22.c3136 (neg2 b106) (neg2 b66) b5

theorem d21281 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ v 19 ∨ v 4 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 6 ∨ v 20 ∨ v 112 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b189 : v 189 := u9x0 (d21280 v h) b7 b5 (neg2 b27) (neg2 b6) b20 b112 b73 (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : ¬ v 235 := u6x5 (d10590 v h) b19 (neg2 b189) b5 (neg2 b163) b17
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b106 : v 106 := u8x0 (d21269 v h) b274 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b36 : v 36 := u4x1 (d19566 v h) b7 (neg2 b204) b153
  have b44 : v 44 := u5x2 h.g39.c5037 b20 b127 (neg2 b204) b235
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b35 : v 35 := u4x1 (d19494 v h) b51 (neg2 b163) b5
  have b67 : ¬ v 67 := u4x1 (d12032 v h) b7 b112 b110
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d21282 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b6 : v 6 := u7x0 (d21258 v h) (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u7x0 (d21263 v h) (neg2 b6) (neg2 b26) b20 b80 (neg2 b2) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b7 : v 7 := u12x0 (d21281 v h) b29 b19 b4 b5 (neg2 b27) (neg2 b6) b20 b112 (neg2 b158) (neg2 b2) (neg2 b78)
  have b82 : v 82 := u8x1 (d21279 v h) (neg2 b7) (neg2 b26) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b163 : v 163 := u10x2 (d21265 v h) b106 b33 (neg2 b7) b5 b3 (neg2 b6) b20 b17 (neg2 b2)
  have b274 : v 274 := u8x1 (d21269 v h) b106 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  exact u3x3 h.g46.c6540 (neg2 b274) (neg2 b163) b5

theorem d21283 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 19 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  exact u8x8 (d17999 v h) b19 b161 b197 (neg2 b69) (neg2 b74) (neg2 b76) b6 b17

theorem d21284 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 36 ∨ v 239 ∨ v 203 ∨ ¬ v 76 ∨ v 237 ∨ v 201 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 79 ∨ v 26 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b35 : v 35 := u7x0 (d21283 v h) b19 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  exact u5x5 h.g35.c4537 b26 b132 (neg2 b158) b204 b240

theorem d21285 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u6x0 (d21282 v h) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b157 : v 157 := u6x2 (d16893 v h) b26 (neg2 b78) b156 (neg2 b158) b154
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b34 : ¬ v 34 := u4x2 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b36)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b122 : ¬ v 122 := u6x2 (d16886 v h) b26 (neg2 b78) b121 b120 b118
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b58 : v 58 := u5x4 h.g36.c4593 b26 b34 (neg2 b158) b204
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  have b41 : ¬ v 41 := u4x2 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b43)
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  have b62 : v 62 := u5x2 h.g21.c3004 b60 b77 b63 b80
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b87 : ¬ v 87 := u3x1 h.g23.c3214 (neg2 b115) b41
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b11 : ¬ v 11 := u4x1 h.g2.c179 (neg2 b2) (neg2 b58) (neg2 b62)
  have b22 : ¬ v 22 := u3x0 (d20421 v h) (neg2 b58) (neg2 b62)
  have b151 : ¬ v 151 := u2x0 h.g25.c3441 b87
  have b174 : ¬ v 174 := u2x0 h.g27.c3590 b87
  have b8 : v 8 := u6x0 (d17286 v h) (neg2 b69) (neg2 b240) b239 b238 b237
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b12 : ¬ v 12 := u6x2 (d21114 v h) (neg2 b8) (neg2 b7) (neg2 b36) b189 b153
  have b248 : ¬ v 248 := u5x2 (d17298 v h) b12 (neg2 b69) b246 b247
  have b176 : ¬ v 176 := u4x1 (d17192 v h) b85 b175 b174
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d21286 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 5 ∨ ¬ v 76 ∨ v 6 ∨ ¬ v 74 ∨ ¬ v 69 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  exact u7x7 (d21283 v h) b35 b19 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17

theorem d21287 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b26 : ¬ v 26 := u6x0 (d21282 v h) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b5 : ¬ v 5 := u15x0 (d21284 v h) (neg2 b36) b239 b203 (neg2 b76) b237 b201 (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b79) b26 (neg2 b158) b17 (neg2 b2)
  have b7 : ¬ v 7 := u6x0 (d21285 v h) b20 b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b35 : v 35 := u7x0 (d21286 v h) b5 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  have b204 : ¬ v 204 := u5x3 (d17233 v h) b7 b203 b201 b202
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  have b34 : ¬ v 34 := u7x0 (d21132 v h) b20 b189 b80 b153 b77 (neg2 b2)
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21288 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u5x0 (d21287 v h) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b34 : v 34 := u7x1 (d21235 v h) b27 b6 (neg2 b26) (neg2 b158) (neg2 b2) (neg2 b78)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b82 : ¬ v 82 := u3x1 h.g22.c3172 (neg2 b110) b36
  have b37 : v 37 := u5x1 h.g17.c2077 b36 b38 b79 b80
  have b116 : v 116 := u3x1 (d17104 v h) b82 b115
  have b21 : ¬ v 21 := u3x1 (d20423 v h) (neg2 b34) (neg2 b37)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  exact u5x5 (d12678 v h) b17 b21 b68 b66 b106

theorem d21289 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 6 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b34 : ¬ v 34 := u5x1 (d20912 v h) (neg2 b20) b153 (neg2 b2) b189
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b22 : v 22 := u5x2 h.g12.c1349 b17 b21 (neg2 b75) b68
  exact u4x4 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d21290 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 26 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u8x7 (d20583 v h) (neg2 b27) (neg2 b2) (neg2 b26) b160 b124 b196 b106
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  exact u7x7 (d21027 v h) (neg2 b20) b115 (neg2 b74) b153 (neg2 b2) b17 b189

theorem d21291 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 189 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 5 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b35 : v 35 := u7x0 (d21286 v h) b5 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  exact u5x5 (d20685 v h) (neg2 b21) (neg2 b20) b153 b189 (neg2 b2)

theorem d21292 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 5 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u10x0 (d21291 v h) b189 (neg2 b69) (neg2 b74) b5 (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u7x7 (d21027 v h) (neg2 b20) b115 (neg2 b74) b153 (neg2 b2) b17 b189

theorem d21293 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 26 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u5x0 (d21287 v h) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b27 : v 27 := u7x0 (d21288 v h) b6 (neg2 b26) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b106 : v 106 := u7x0 (d21290 v h) (neg2 b27) b6 (neg2 b26) (neg2 b20) b17 (neg2 b2)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u5x3 (d16648 v h) (neg2 b106) (neg2 b78) (neg2 b25) (neg2 b3)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b189 : v 189 := u9x0 (d21292 v h) (neg2 b69) (neg2 b74) b5 (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : ¬ v 235 := u6x5 (d10590 v h) b19 (neg2 b189) b5 (neg2 b163) b17
  have b248 : v 248 := u5x0 (d16971 v h) b310 (neg2 b74) b311 b309
  have b11 : v 11 := u6x0 (d18335 v h) b311 b275 b310 b274 (neg2 b74)
  have b41 : v 41 := u4x2 (d8014 v h) b17 b235 (neg2 b189)
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b76 : ¬ v 76 := u6x4 (d17074 v h) (neg2 b248) b22 b367 b365 b366
  have b75 : ¬ v 75 := u6x5 (d17022 v h) (neg2 b248) b22 b337 b338 b339
  exact u7x7 (d16839 v h) b43 b75 b6 b76 (neg2 b69) (neg2 b41) b73

theorem d21294 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 66 ∨ v 106 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  exact u5x5 (d20685 v h) (neg2 b21) (neg2 b20) b153 b189 (neg2 b2)

theorem d21295 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 77 ∨ v 174 ∨ v 210 ∨ v 246 ∨ v 138 ∨ v 30 ∨ v 22 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b174 : ¬ v 174 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b210 : ¬ v 210 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b246 : ¬ v 246 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b139 : ¬ v 139 := u3x0 h.g24.c3369 (neg2 b76) b22
  have b248 : v 248 := u9x1 (d11501 v h) (neg2 b77) b138 b210 b174 b175 b211 b139 b30
  exact u5x5 (d17299 v h) (neg2 b77) b30 (neg2 b248) b246 b247

theorem d21296 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b189 : v 189 := u7x6 (d21027 v h) (neg2 b20) b115 (neg2 b74) b153 (neg2 b2) b17
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d21297 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b110 : v 110 := u4x1 (d17369 v h) b7 b111 b112
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b8 : v 8 := u3x2 h.g22.c3170 (neg2 b110) (neg2 b70)
  have b66 : ¬ v 66 := u3x1 h.g22.c3169 (neg2 b110) b7
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b3 : v 3 := u6x0 (d21294 v h) b66 b106 (neg2 b20) b17 (neg2 b2)
  have b76 : v 76 := u7x0 (d21296 v h) (neg2 b3) (neg2 b75) (neg2 b6) (neg2 b20) b17 (neg2 b2)
  have b5 : v 5 := u7x1 (d17516 v h) b19 b160 b124 b196 b106 (neg2 b76)
  have b77 : ¬ v 77 := u8x1 (d21295 v h) (neg2 b76) b174 b210 b246 b138 b30 b22
  exact u7x7 (d18720 v h) b79 b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)

theorem d21298 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 29 ∨ v 19 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 20 ∨ v 112 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b66 : v 66 := u6x1 (d21294 v h) b3 b106 (neg2 b20) b17 (neg2 b2)
  have b274 : v 274 := u8x1 (d21269 v h) b106 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b116 : v 116 := u4x1 (d16322 v h) (neg2 b66) b5 b17
  have b110 : ¬ v 110 := u3x0 h.g22.c3169 (neg2 b66) b7
  have b196 : ¬ v 196 := u3x0 h.g28.c3732 (neg2 b66) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3500 (neg2 b66) b5
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b35 : v 35 := u7x1 (d12483 v h) (neg2 b84) b197 b161 b160 b196 b5
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  exact u5x5 (d17191 v h) b29 (neg2 b78) b171 (neg2 b172) b170

theorem d21299 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 74 ∨ v 153 ∨ v 19 ∨ v 5 ∨ ¬ v 27 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b189 : v 189 := u5x3 (d20685 v h) (neg2 b21) (neg2 b20) b153 (neg2 b2)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  exact u3x3 h.g26.c3512 (neg2 b161) (neg2 b83) b35

theorem d21300 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 74 ∨ v 153 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b115 : v 115 := u7x1 (d21027 v h) (neg2 b20) (neg2 b74) b153 (neg2 b2) b17 b189
  have b21 : ¬ v 21 := u5x0 (d20685 v h) (neg2 b20) b153 b189 (neg2 b2)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c414 (neg2 b20) (neg2 b24) (neg2 b36)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21301 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 53 ∨ ¬ v 37 ∨ v 35 ∨ v 168 ∨ ¬ v 248 ∨ v 76 ∨ v 5 ∨ ¬ v 26 ∨ v 132 ∨ v 73 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  have b54 : v 54 := u5x3 h.g42.c5673 b30 b132 b168 (neg2 b248)
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  exact u4x4 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b53) (neg2 b54)

theorem d21302 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b20 : v 20 := u5x0 (d21287 v h) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u6x0 (d21293 v h) (neg2 b26) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u7x0 (d21297 v h) (neg2 b6) (neg2 b26) (neg2 b20) b80 (neg2 b2) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : v 106 := u10x0 (d21298 v h) b29 b19 b5 b3 (neg2 b6) (neg2 b20) b112 (neg2 b2) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b76 : ¬ v 76 := u9x0 (d21299 v h) (neg2 b74) b153 b19 b5 (neg2 b27) (neg2 b20) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b189 : v 189 := u6x0 (d21300 v h) (neg2 b74) b153 (neg2 b20) b17 (neg2 b2)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7004 (neg2 b163) b5
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b8 : ¬ v 8 := u4x0 h.g2.c215 (neg2 b10) (neg2 b20) (neg2 b21)
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b75 : v 75 := u12x0 (d21301 v h) (neg2 b53) (neg2 b37) b35 b168 (neg2 b248) b76 b5 (neg2 b26) b132 b73 (neg2 b2)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d21303 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b35 : v 35 := u7x0 (d21283 v h) b19 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b153 : ¬ v 153 := u5x2 (d17163 v h) (neg2 b74) b17 b152 b151
  exact u5x5 (d20685 v h) (neg2 b21) (neg2 b20) b153 b189 (neg2 b2)

theorem d21304 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 79 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  have b189 : ¬ v 189 := u9x3 (d17779 v h) b33 b6 b76 (neg2 b74) (neg2 b69) (neg2 b79) b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  exact u7x7 (d21027 v h) (neg2 b20) b115 (neg2 b74) b153 (neg2 b2) b17 b189

theorem d21305 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b20 : v 20 := u5x0 (d21287 v h) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u5x0 (d21302 v h) b80 (neg2 b158) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b27 : v 27 := u3x2 h.g22.c3138 (neg2 b106) (neg2 b78)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b76 : v 76 := u8x0 (d21304 v h) (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b79) (neg2 b20) b17 (neg2 b2)
  have b19 : v 19 := u8x1 (d21303 v h) (neg2 b76) (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b20) b17 (neg2 b2)
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b189 : v 189 := u9x0 (d21292 v h) (neg2 b69) (neg2 b74) b5 (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  exact u4x4 (d17918 v h) b33 (neg2 b189) (neg2 b76) b17

theorem d21306 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 3 ∨ v 6 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : v 34 := u7x1 (d21235 v h) b27 b6 (neg2 b26) (neg2 b158) (neg2 b2) (neg2 b78)
  exact u7x7 (d21254 v h) b3 (neg2 b34) b27 b6 (neg2 b26) (neg2 b2) (neg2 b78)

theorem d21307 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b116 : v 116 := u6x1 (d20799 v h) (neg2 b107) b17 b153 b189 (neg2 b2)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b27 : v 27 := u6x0 (d21306 v h) b3 b6 (neg2 b158) (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b7 : ¬ v 7 := u10x2 (d21240 v h) b3 b163 (neg2 b27) b6 (neg2 b26) b20 (neg2 b158) b17 (neg2 b2)
  have b30 : ¬ v 30 := u6x1 (d20922 v h) (neg2 b27) b153 (neg2 b26) (neg2 b2) b189
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b112 : v 112 := u12x10 (d21251 v h) b3 b204 (neg2 b199) b189 b7 b19 b5 (neg2 b27) b6 b20 b73
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b52 : v 52 := u3x2 h.g23.c3190 (neg2 b112) (neg2 b92)
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b168 : ¬ v 168 := u6x1 (d20947 v h) b28 b7 b166 (neg2 b78) (neg2 b80)
  have b54 : ¬ v 54 := u4x3 h.g7.c664 (neg2 b36) (neg2 b38) (neg2 b52)
  have b240 : ¬ v 240 := u5x1 (d17281 v h) b7 b239 b238 b237
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d21308 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 3 ∨ v 6 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b76 : v 76 := u5x4 h.g10.c1126 b6 b73 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d21309 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 26 ∨ ¬ v 3 ∨ v 6 ∨ v 20 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b27 : v 27 := u6x0 (d21308 v h) (neg2 b3) b6 (neg2 b80) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b76 : ¬ v 76 := u8x7 (d20583 v h) (neg2 b27) (neg2 b2) (neg2 b26) b160 b124 b196 b106
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b13 : v 13 := u6x3 (d18571 v h) (neg2 b80) b250 b214 b31 b178
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b23 : ¬ v 23 := u3x0 (d20389 v h) (neg2 b13) (neg2 b2)
  have b77 : ¬ v 77 := u5x4 (d15062 v h) b23 b31 (neg2 b74) (neg2 b80)
  have b24 : v 24 := u5x4 h.g13.c1450 b20 b77 (neg2 b74) (neg2 b75)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21310 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 7 ∨ v 277 ∨ ¬ v 69 ∨ ¬ v 74 ∨ v 19 ∨ v 5 ∨ v 4 ∨ ¬ v 3 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u14x3 (d21249 v h) (neg2 b8) (neg2 b74) (neg2 b69) b277 b4 (neg2 b3) (neg2 b7) b19 b5 b6 b20 (neg2 b158) b17
  have b235 : v 235 := u7x0 (d21243 v h) (neg2 b8) (neg2 b3) b163 b127 b20 b17
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b279 : v 279 := u6x2 (d16919 v h) b4 (neg2 b158) (neg2 b69) b277 b280
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u3x3 h.g46.c6581 (neg2 b279) (neg2 b199) b6

theorem d21311 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 136 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 29 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b172 : ¬ v 172 := u5x3 (d17191 v h) b29 (neg2 b78) b171 b170
  have b244 : ¬ v 244 := u5x2 (d17295 v h) b29 (neg2 b78) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17247 v h) b29 (neg2 b78) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21312 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ ¬ v 69 ∨ v 112 ∨ ¬ v 74 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 29 ∨ v 19 ∨ v 5 ∨ v 4 ∨ ¬ v 3 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b79 : ¬ v 79 := u7x0 (d21311 v h) b136 b171 b207 b243 b29 (neg2 b78)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  exact u13x13 (d21310 v h) (neg2 b8) (neg2 b7) b277 (neg2 b69) (neg2 b74) b19 b5 b4 (neg2 b3) b6 b20 (neg2 b158) b17

theorem d21313 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u6x0 (d21307 v h) b6 b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u6x0 (d21308 v h) (neg2 b3) b6 (neg2 b80) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21309 v h) (neg2 b26) (neg2 b3) b6 b20 (neg2 b80) (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u5x3 (d16648 v h) (neg2 b106) (neg2 b78) (neg2 b25) (neg2 b3)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b136 : v 136 := u17x0 (d21312 v h) (neg2 b69) b112 (neg2 b74) b171 b207 b243 b29 b19 b5 b4 (neg2 b3) b6 b20 (neg2 b158) b17 (neg2 b78)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b134 : v 134 := u5x4 (d17135 v h) b29 (neg2 b78) (neg2 b136) b135
  have b21 : ¬ v 21 := u3x0 (d20390 v h) (neg2 b2) (neg2 b9)
  have b79 : ¬ v 79 := u3x1 h.g24.c3337 (neg2 b134) b29
  have b75 : ¬ v 75 := u4x1 (d16373 v h) b21 b17 (neg2 b74)
  have b76 : ¬ v 76 := u5x4 h.g13.c1500 b20 b21 (neg2 b74) b79
  exact u8x8 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)

theorem d21314 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u6x0 (d21307 v h) b6 b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u6x0 (d21313 v h) b6 b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d21315 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 5 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 189 ∨ v 68 ∨ v 3 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x2 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b40)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d21316 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 27 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b75 : v 75 := u5x3 h.g14.c1690 b27 b73 (neg2 b78) (neg2 b80)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b32 : ¬ v 32 := u6x0 (d18840 v h) (neg2 b31) (neg2 b26) (neg2 b2) b189 b153
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b79 : ¬ v 79 := u5x3 h.g14.c1693 b27 b73 (neg2 b78) (neg2 b80)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b77 : ¬ v 77 := u5x1 (d15012 v h) (neg2 b78) (neg2 b80) b27 b19
  have b16 : ¬ v 16 := u9x0 (d21315 v h) (neg2 b5) b182 b254 b218 b189 b68 b3 (neg2 b6)
  have b8 : v 8 := u5x0 h.g11.c1203 b77 (neg2 b70) b79 b16
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b36 : v 36 := u4x1 (d19599 v h) b7 b189 b153
  have b10 : ¬ v 10 := u6x1 (d20927 v h) (neg2 b8) (neg2 b36) b153 b189 (neg2 b6)
  have b14 : ¬ v 14 := u4x1 h.g3.c273 (neg2 b8) (neg2 b36) (neg2 b39)
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d21317 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b75 : v 75 := u5x3 h.g14.c1690 b27 b73 (neg2 b78) (neg2 b80)
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b5 : ¬ v 5 := u7x0 (d21316 v h) b27 b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b19 : v 19 := u8x3 (d20983 v h) b27 b196 b124 b106 b160 b5 (neg2 b80)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b66 : ¬ v 66 := u4x1 (d7886 v h) b76 b13 b5
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  have b21 : ¬ v 21 := u7x2 (d13130 v h) (neg2 b19) b68 b67 (neg2 b6) b5 b66
  exact u5x5 h.g12.c1337 b17 b21 (neg2 b74) b67 b68

theorem d21318 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 171 ∨ v 29 ∨ v 5 ∨ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b274 : v 274 := u8x1 (d21269 v h) b106 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b170 : v 170 := u5x4 (d17191 v h) b29 (neg2 b78) b171 (neg2 b172)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b21 : v 21 := u3x2 h.g27.c3568 (neg2 b170) (neg2 b75)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  exact u4x4 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35) (neg2 b37)

theorem d21319 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 82 ∨ v 189 ∨ ¬ v 7 ∨ v 66 ∨ v 196 ∨ ¬ v 74 ∨ v 19 ∨ v 5 ∨ v 4 ∨ ¬ v 27 ∨ v 3 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 158 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b163 : ¬ v 163 := u13x4 (d21270 v h) (neg2 b76) b66 b196 (neg2 b74) (neg2 b7) b19 b5 (neg2 b27) (neg2 b6) b20 b17 (neg2 b2)
  have b267 : ¬ v 267 := u12x3 (d21264 v h) (neg2 b76) b33 b189 b82 b4 b5 b3 (neg2 b6) (neg2 b158) b17 (neg2 b2)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d17360 v h) b17 b266 b267

theorem d21320 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 79 ∨ v 182 ∨ v 254 ∨ v 218 ∨ v 82 ∨ ¬ v 35 ∨ v 189 ∨ ¬ v 74 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 29 ∨ v 3 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b24 : v 24 := u5x4 h.g13.c1501 b20 b21 (neg2 b74) b79
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b68 : v 68 := u5x4 h.g12.c1337 b17 b21 (neg2 b74) b67
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b170 : ¬ v 170 := u3x0 h.g27.c3570 (neg2 b83) b37
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b242 : ¬ v 242 := u3x0 h.g32.c4034 (neg2 b83) b37
  have b208 : ¬ v 208 := u5x2 (d17247 v h) b29 (neg2 b78) b207 b206
  have b275 : v 275 := u7x1 (d16502 v h) b170 b243 b171 b21 b242 (neg2 b74)
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d21321 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 214 ∨ v 189 ∨ v 3 ∨ ¬ v 6 ∨ v 20 ∨ ¬ v 80 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : v 27 := u6x0 (d21317 v h) b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b182 : ¬ v 182 := u3x0 h.g27.c3644 (neg2 b78) b32
  have b254 : ¬ v 254 := u3x0 h.g33.c4108 (neg2 b78) b32
  have b218 : ¬ v 218 := u3x0 h.g30.c3876 (neg2 b78) b32
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21318 v h) b171 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b21 : v 21 := u18x0 (d21320 v h) b79 b182 b254 b218 b82 (neg2 b35) b189 (neg2 b74) b171 b207 b243 b29 b3 (neg2 b6) b20 (neg2 b2) (neg2 b78)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b23 : ¬ v 23 := u10x0 (d21274 v h) b10 (neg2 b35) b189 b214 b3 (neg2 b6) (neg2 b26) (neg2 b2) (neg2 b78)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b250 : ¬ v 250 := u3x0 h.g32.c4082 (neg2 b74) b23
  have b14 : ¬ v 14 := u4x1 h.g2.c241 (neg2 b6) (neg2 b27) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  exact u5x5 h.g10.c1099 b3 b10 (neg2 b70) b14 b68

theorem d21322 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 75 ∨ v 3 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b6 : v 6 := u5x0 (d21314 v h) b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u6x0 (d21317 v h) b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21318 v h) b171 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b7 : v 7 := u12x0 (d21281 v h) b29 b19 b4 b5 (neg2 b27) (neg2 b6) b20 b112 (neg2 b158) (neg2 b2) (neg2 b78)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b76 : ¬ v 76 := u17x0 (d21319 v h) b82 b189 (neg2 b7) b66 b196 (neg2 b74) b19 b5 b4 (neg2 b27) b3 (neg2 b6) b20 (neg2 b158) b17 (neg2 b2)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b50 : ¬ v 50 := u8x0 (d18272 v h) (neg2 b26) (neg2 b11) b75 (neg2 b27) b73 (neg2 b2) b76
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b79 : v 79 := u9x0 (d21321 v h) b214 b189 b3 (neg2 b6) b20 (neg2 b80) (neg2 b2) (neg2 b78)
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b136 : v 136 := u7x1 (d21311 v h) (neg2 b79) b171 b207 b243 b29 (neg2 b78)
  exact u4x4 (d17128 v h) b82 (neg2 b136) b135 b134

theorem d21323 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 3 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b6 : v 6 := u5x0 (d21314 v h) b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : v 27 := u6x0 (d21317 v h) b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21318 v h) b171 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b7 : v 7 := u12x0 (d21281 v h) b29 b19 b4 b5 (neg2 b27) (neg2 b6) b20 b112 (neg2 b158) (neg2 b2) (neg2 b78)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : v 189 := u7x0 (d21322 v h) b75 b3 b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : ¬ v 235 := u6x5 (d10590 v h) b19 (neg2 b189) b5 (neg2 b163) b17
  have b76 : ¬ v 76 := u13x0 (d21270 v h) b66 b196 (neg2 b74) (neg2 b163) (neg2 b7) b19 b5 (neg2 b27) (neg2 b6) b20 b17 (neg2 b2)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u6x0 (d18335 v h) b311 b275 b310 b274 (neg2 b74)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  have b242 : v 242 := u5x4 (d17295 v h) b29 (neg2 b78) (neg2 b244) b243
  have b199 : v 199 := u5x3 h.g39.c5034 b20 b127 b44 b235
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b35 : v 35 := u4x0 (d19484 v h) b5 (neg2 b163) (neg2 b199)
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d21324 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u5x0 (d21314 v h) b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b27 : v 27 := u6x0 (d21317 v h) b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21318 v h) b171 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b165 : ¬ v 165 := u3x0 h.g26.c3535 (neg2 b74) b20
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b7 : v 7 := u12x0 (d21281 v h) b29 b19 b4 b5 (neg2 b27) (neg2 b6) b20 b112 (neg2 b158) (neg2 b2) (neg2 b78)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b75 : v 75 := u6x0 (d21323 v h) b3 b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b132 : ¬ v 132 := u6x5 (d17123 v h) (neg2 b77) b28 b131 b130 b129
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  have b168 : ¬ v 168 := u6x2 (d17178 v h) (neg2 b77) b28 b167 b165 b166
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b208 : ¬ v 208 := u5x3 h.g41.c5344 b29 b132 b168 b240
  have b136 : ¬ v 136 := u5x1 h.g41.c5368 b29 b168 b204 b240
  have b244 : ¬ v 244 := u5x4 h.g41.c5342 b29 b132 b168 b204
  have b172 : ¬ v 172 := u5x2 h.g41.c5350 b29 b132 b204 b240
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21325 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 189 ∨ v 153 ∨ ¬ v 21 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21326 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u5x0 (d21314 v h) b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u5x0 (d21324 v h) b20 (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b79 : ¬ v 79 := u5x3 h.g14.c1693 b27 b73 (neg2 b78) (neg2 b80)
  have b75 : v 75 := u5x3 h.g14.c1690 b27 b73 (neg2 b78) (neg2 b80)
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b77 : v 77 := u5x1 h.g13.c1447 b20 (neg2 b74) b79 b24
  have b19 : v 19 := u5x4 (d15012 v h) (neg2 b78) (neg2 b77) (neg2 b80) b27
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d21327 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 20 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : v 106 := u7x0 (d21290 v h) (neg2 b27) b6 (neg2 b26) (neg2 b20) b17 (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u5x3 (d16648 v h) (neg2 b106) (neg2 b78) (neg2 b25) (neg2 b3)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b76 : ¬ v 76 := u8x0 (d21303 v h) b19 (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b20) b17 (neg2 b2)
  have b189 : v 189 := u9x0 (d21292 v h) (neg2 b69) (neg2 b74) b5 (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  exact u5x5 (d17777 v h) (neg2 b75) b33 (neg2 b189) (neg2 b74) b17

theorem d21328 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 74 ∨ ¬ v 69 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 20 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  have b153 : ¬ v 153 := u5x3 (d17574 v h) (neg2 b75) (neg2 b74) b33 b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  exact u6x6 (d21300 v h) b189 (neg2 b74) b153 (neg2 b20) b17 (neg2 b2)

theorem d21329 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b20 : v 20 := u4x0 (d21326 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u5x0 (d21289 v h) b6 (neg2 b20) b17 (neg2 b2)
  have b27 : v 27 := u6x0 (d21308 v h) (neg2 b3) b6 (neg2 b80) (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u6x0 (d21327 v h) (neg2 b27) b6 (neg2 b20) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b154 : ¬ v 154 := u3x0 (d16658 v h) (neg2 b101) (neg2 b3)
  have b156 : v 156 := u6x3 (d16893 v h) b26 (neg2 b78) b157 (neg2 b158) b154
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u8x0 (d21328 v h) (neg2 b74) (neg2 b69) (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b19 : v 19 := u8x1 (d21303 v h) (neg2 b76) (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b20) b17 (neg2 b2)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b34 : v 34 := u3x2 h.g25.c3479 (neg2 b156) (neg2 b83)
  exact u3x3 (d20431 v h) (neg2 b34) (neg2 b19) b5

theorem d21330 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d21329 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b20 : v 20 := u4x0 (d21326 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b7 : ¬ v 7 := u3x0 (d20413 v h) (neg2 b20) (neg2 b2)
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : v 27 := u6x0 (d21317 v h) b3 (neg2 b6) (neg2 b80) (neg2 b2) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b29 : ¬ v 29 := u5x0 (d21238 v h) (neg2 b27) (neg2 b26) b17 (neg2 b2)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u8x0 (d21318 v h) b171 b29 b5 b3 (neg2 b6) (neg2 b2) (neg2 b78)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b189 : v 189 := u6x0 (d21300 v h) (neg2 b74) b153 (neg2 b20) b17 (neg2 b2)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b21 : v 21 := u6x1 (d16976 v h) (neg2 b244) b310 (neg2 b74) b311 b309
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b242 : v 242 := u5x4 (d17295 v h) b29 (neg2 b78) (neg2 b244) b243
  have b8 : ¬ v 8 := u4x0 h.g2.c215 (neg2 b10) (neg2 b20) (neg2 b21)
  have b79 : ¬ v 79 := u3x1 h.g32.c4033 (neg2 b242) b29
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 (d17369 v h) b7 b110 b111 b112

theorem d21331 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b80 : v 80 := u4x0 (d21305 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b20 : v 20 := u4x0 (d21326 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b6 : v 6 := u4x0 (d21329 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b3 : v 3 := u4x0 (d21330 v h) (neg2 b158) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b75 : v 75 := u5x3 h.g14.c1690 b27 b73 (neg2 b78) (neg2 b80)
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b76 : v 76 := u7x0 (d21296 v h) (neg2 b3) (neg2 b75) (neg2 b6) (neg2 b20) b17 (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  exact u6x6 (d15274 v h) (neg2 b76) b250 b214 b178 b23 b13

theorem d21332 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 27 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d21333 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b101 : ¬ v 101 := u3x0 (d20572 v h) b106 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b76 : v 76 := u5x0 (d21332 v h) b27 b6 (neg2 b2) (neg2 b78)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b189 : v 189 := u6x4 (d20799 v h) (neg2 b107) b116 b17 b153 (neg2 b2)
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d21334 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 66 ∨ ¬ v 74 ∨ v 93 ∨ ¬ v 69 ∨ ¬ v 26 ∨ v 112 ∨ v 20 ∨ ¬ v 27 ∨ v 6 ∨ ¬ v 261 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b35 : v 35 := u7x0 (d21286 v h) b5 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b161 : v 161 := u5x2 (d17168 v h) b5 (neg2 b163) b162 b160
  have b21 : v 21 := u5x1 h.g12.c1329 b17 b66 b67 (neg2 b76)
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b41 : v 41 := u3x2 h.g23.c3214 (neg2 b115) (neg2 b87)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b8 : ¬ v 8 := u7x2 (d21248 v h) b235 b199 (neg2 b3) b127 b20 b17
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b111 : v 111 := u5x3 (d17373 v h) b8 (neg2 b69) b110 b112
  have b16 : ¬ v 16 := u4x1 h.g3.c287 (neg2 b3) (neg2 b41) (neg2 b48)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b148 : ¬ v 148 := u3x1 h.g45.c6437 (neg2 b261) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b255 : ¬ v 255 := u3x0 h.g33.c4116 (neg2 b79) b32
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b256 : v 256 := u8x2 (d17392 v h) (neg2 b69) b148 b182 b218 b219 b183 b16
  exact u4x4 (d17312 v h) b93 (neg2 b256) b254 b255

theorem d21335 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ v 20 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b27 : v 27 := u4x0 (d21333 v h) b6 (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b70 : ¬ v 70 := u9x0 (d21246 v h) (neg2 b261) b19 b5 b6 b20 b80 b17 (neg2 b78)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b76 : ¬ v 76 := u13x0 (d21334 v h) b66 (neg2 b74) b93 (neg2 b69) (neg2 b26) b112 b20 (neg2 b27) b6 (neg2 b261) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b21 : v 21 := u5x1 h.g13.c1502 b20 (neg2 b74) (neg2 b75) b80
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  exact u9x9 (d20268 v h) (neg2 b78) b184 b147 b255 b219 b32 b16 b93 (neg2 b69)

theorem d21336 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 36 ∨ v 203 ∨ ¬ v 76 ∨ v 201 ∨ ¬ v 74 ∨ ¬ v 204 ∨ ¬ v 69 ∨ ¬ v 79 ∨ ¬ v 27 ∨ v 6 ∨ v 17 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b203 : ¬ v 203 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b35 : v 35 := u7x0 (d21283 v h) b19 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b202 : v 202 := u5x4 (d17233 v h) b7 b203 b201 (neg2 b204)
  exact u3x3 h.g29.c3776 (neg2 b202) (neg2 b79) b28

theorem d21337 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 20 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b27 : v 27 := u4x0 (d21333 v h) b6 (neg2 b2) (neg2 b78)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b26 : ¬ v 26 := u6x0 (d21335 v h) b80 b20 b6 (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b79 : v 79 := u5x0 (d21102 v h) b80 b26 (neg2 b2) (neg2 b78)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b121 : v 121 := u6x3 (d16886 v h) b26 (neg2 b78) (neg2 b122) b120 b118
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b75 : ¬ v 75 := u5x3 h.g13.c1448 b20 b77 (neg2 b74) b80
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b76 : v 76 := u8x4 (d17778 v h) (neg2 b27) b75 (neg2 b25) b6 (neg2 b69) b17 (neg2 b3)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b203 : ¬ v 203 := u3x0 h.g29.c3783 (neg2 b76) b20
  have b115 : v 115 := u4x1 (d16438 v h) (neg2 b76) b17 (neg2 b74)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b5 : ¬ v 5 := u13x0 (d21336 v h) (neg2 b36) b203 (neg2 b76) b201 (neg2 b74) (neg2 b204) (neg2 b69) (neg2 b79) (neg2 b27) b6 b17 (neg2 b2)
  have b35 : v 35 := u7x0 (d21286 v h) b5 (neg2 b76) b6 (neg2 b74) (neg2 b69) b17
  have b33 : ¬ v 33 := u4x2 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b35)
  have b189 : ¬ v 189 := u4x1 (d17918 v h) b33 (neg2 b76) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3446 (neg2 b83) b33
  have b37 : v 37 := u7x0 (d19714 v h) b9 b67 b151 (neg2 b84) b33 b189
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  exact u4x4 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37) (neg2 b39)

theorem d21338 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 20 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b80 : v 80 := u5x0 (d21337 v h) b20 b6 (neg2 b2) (neg2 b78)
  have b27 : v 27 := u4x0 (d21333 v h) b6 (neg2 b2) (neg2 b78)
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : v 106 := u8x0 (d21309 v h) (neg2 b26) (neg2 b3) b6 b20 (neg2 b80) (neg2 b2) (neg2 b78)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b107 : ¬ v 107 := u2x1 h.g56.c7478 (neg2 b106)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u5x3 (d16648 v h) (neg2 b106) (neg2 b78) (neg2 b25) (neg2 b3)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b93 : ¬ v 93 := u4x0 (d20234 v h) (neg2 b26) (neg2 b25) (neg2 b101)
  have b76 : ¬ v 76 := u13x0 (d21334 v h) b66 (neg2 b74) b93 (neg2 b69) (neg2 b26) b112 b20 (neg2 b27) b6 (neg2 b261) b17 (neg2 b2)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b75 : v 75 := u8x1 (d17778 v h) (neg2 b27) (neg2 b25) b6 b76 (neg2 b69) b17 (neg2 b3)
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b32 : ¬ v 32 := u7x0 (d17783 v h) b153 (neg2 b26) (neg2 b35) (neg2 b27) (neg2 b2) b189
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : v 8 := u5x0 (d17373 v h) (neg2 b69) b110 b111 b112
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b147 : ¬ v 147 := u3x0 h.g25.c3419 (neg2 b75) b24
  have b15 : v 15 := u4x3 (d10805 v h) b24 (neg2 b74) (neg2 b75)
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b16 : ¬ v 16 := u4x3 h.g0.c22 (neg2 b7) (neg2 b15) (neg2 b8)
  exact u9x9 (d20268 v h) (neg2 b78) b184 b147 b255 b219 b32 b16 b93 (neg2 b69)

theorem d21339 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b80 : v 80 := u5x0 (d21337 v h) b20 b6 (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u5x0 (d21338 v h) b20 b6 (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b118 : ¬ v 118 := u2x0 (d20160 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b120 : v 120 := u6x4 (d16886 v h) b26 (neg2 b78) (neg2 b122) b121 b118
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : ¬ v 79 := u3x1 h.g23.c3246 (neg2 b120) b26
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d21340 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b27 : v 27 := u4x0 (d21333 v h) b6 (neg2 b2) (neg2 b78)
  have b20 : v 20 := u4x0 (d21339 v h) b6 (neg2 b2) (neg2 b78)
  have b26 : ¬ v 26 := u6x0 (d21327 v h) (neg2 b27) b6 (neg2 b20) (neg2 b2) (neg2 b78)
  have b101 : v 101 := u3x1 (d12742 v h) b26 (neg2 b78)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x1 (d20572 v h) (neg2 b101) b6
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b76 : v 76 := u8x0 (d21328 v h) (neg2 b74) (neg2 b69) (neg2 b27) b6 (neg2 b20) b17 (neg2 b2)
  have b189 : v 189 := u6x0 (d21300 v h) (neg2 b74) b153 (neg2 b20) b17 (neg2 b2)
  have b19 : v 19 := u8x1 (d21303 v h) (neg2 b76) (neg2 b27) (neg2 b74) (neg2 b69) (neg2 b20) b17 (neg2 b2)
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33) (neg2 b35)

theorem d21341 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : v 6 := u3x0 (d21340 v h) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b80 : v 80 := u7x4 (d21263 v h) b27 (neg2 b6) (neg2 b26) b20 (neg2 b2) (neg2 b78)
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b76 : ¬ v 76 := u6x0 (d15274 v h) b250 b214 b178 b23 b13
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b21 : v 21 := u5x1 h.g12.c1343 b17 (neg2 b74) b23 b68
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b9 : ¬ v 9 := u3x2 (d20390 v h) (neg2 b21) (neg2 b2)
  have b24 : ¬ v 24 := u5x0 (d21325 v h) b189 b153 (neg2 b21) (neg2 b2)
  have b37 : v 37 := u4x0 (d19537 v h) b9 b153 b189
  have b77 : v 77 := u5x1 h.g13.c1450 b20 (neg2 b74) (neg2 b75) b24
  have b19 : v 19 := u5x4 (d15012 v h) (neg2 b78) (neg2 b77) (neg2 b80) b27
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c407 (neg2 b19) (neg2 b21) (neg2 b35) (neg2 b37)

theorem d21342 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b17 : ¬ v 17 := u3x0 (d21234 v h) (neg2 b2) (neg2 b78)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b158 : ¬ v 158 := u3x0 (d21331 v h) (neg2 b2) (neg2 b78)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u3x1 (d17360 v h) b17 b267
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b6 : v 6 := u3x0 (d21340 v h) (neg2 b2) (neg2 b78)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b20 : v 20 := u3x0 (d21341 v h) (neg2 b2) (neg2 b78)
  have b76 : v 76 := u7x0 (d21296 v h) (neg2 b3) (neg2 b75) (neg2 b6) (neg2 b20) b17 (neg2 b2)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b189 : v 189 := u6x4 (d20799 v h) (neg2 b107) b116 b17 b153 (neg2 b2)
  exact u5x5 (d17221 v h) b33 (neg2 b82) b188 b187 (neg2 b189)

theorem d21343 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 27 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b21 : v 21 := u5x1 h.g12.c1334 b17 b66 b23 b68
  have b37 : v 37 := u5x1 h.g15.c1823 b33 b66 b39 (neg2 b84)
  exact u3x3 (d20423 v h) (neg2 b34) (neg2 b21) (neg2 b37)

theorem d21344 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 80 ∨ v 20 ∨ v 27 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b77 : ¬ v 77 := u7x2 (d18019 v h) b19 b27 (neg2 b199) b196 (neg2 b75) (neg2 b76)
  have b22 : v 22 := u5x2 h.g13.c1457 b20 b77 (neg2 b75) b80
  have b38 : ¬ v 38 := u3x0 (d20399 v h) (neg2 b22) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  exact u4x4 (d19538 v h) b11 b38 b189 b153

theorem d21345 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 27 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u4x0 (d21343 v h) b27 b6 (neg2 b78)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d21346 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 27 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b76 : v 76 := u4x0 (d21345 v h) b27 b6 (neg2 b78)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b74 : ¬ v 74 := u4x3 (d16437 v h) (neg2 b76) (neg2 b75) b17
  have b3 : v 3 := u4x0 (d21343 v h) b27 b6 (neg2 b78)
  have b71 : ¬ v 71 := u4x1 (d17564 v h) b6 (neg2 b70) b73
  have b80 : v 80 := u6x1 (d21344 v h) (neg2 b76) b20 b27 b6 (neg2 b78)
  have b31 : v 31 := u5x3 h.g14.c1687 b27 b73 b74 (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u3x1 (d20408 v h) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b72 : ¬ v 72 := u5x4 h.g10.c1127 b6 b73 (neg2 b70) b14
  have b40 : v 40 := u5x4 h.g15.c1824 b33 b37 b66 b39
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b24 : ¬ v 24 := u3x1 (d20424 v h) (neg2 b34) (neg2 b40)
  have b77 : ¬ v 77 := u5x1 (d15012 v h) (neg2 b78) (neg2 b80) b27 b19
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u5x5 h.g13.c1462 b20 b77 b22 b23 b24

theorem d21347 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b76 : v 76 := u4x0 (d21345 v h) b27 b6 (neg2 b78)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b20 : v 20 := u4x0 (d21346 v h) b27 b6 (neg2 b78)
  have b36 : v 36 := u6x3 (d20591 v h) b153 b189 b37 (neg2 b21) (neg2 b20)
  exact u3x3 (d20414 v h) (neg2 b36) (neg2 b20) (neg2 b34)

theorem d21348 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x0 (d21347 v h) b6 (neg2 b78)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b76 : ¬ v 76 := u4x3 (d20548 v h) b17 (neg2 b75) b3
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b50 : ¬ v 50 := u4x3 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b43 : v 43 := u5x2 h.g37.c4763 b6 b35 b194 b230
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d21349 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 20 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b3 : v 3 := u3x0 (d21348 v h) b6 (neg2 b78)
  have b27 : v 27 := u3x0 (d21347 v h) b6 (neg2 b78)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b112 : ¬ v 112 := u3x0 h.g22.c3187 (neg2 b76) b20
  have b239 : ¬ v 239 := u3x0 h.g32.c4015 (neg2 b76) b20
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b29 : ¬ v 29 := u3x1 (d20403 v h) (neg2 b26) (neg2 b21)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b235 : ¬ v 235 := u5x2 (d17279 v h) (neg2 b89) b51 b233 b234
  have b8 : ¬ v 8 := u7x1 (d21243 v h) b235 (neg2 b3) b163 b127 b20 b17
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b28 : ¬ v 28 := u4x1 h.g6.c563 (neg2 b25) (neg2 b49) (neg2 b52)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b240 : v 240 := u5x4 h.g41.c5395 b29 b37 b168 b204
  exact u6x6 (d17283 v h) (neg2 b77) b28 (neg2 b240) b239 b238 b237

theorem d21350 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b3 : v 3 := u3x0 (d21348 v h) b6 (neg2 b78)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b27 : v 27 := u3x0 (d21347 v h) b6 (neg2 b78)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b267 : v 267 := u3x2 (d17360 v h) b17 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b74 : v 74 := u6x1 (d18037 v h) (neg2 b25) b76 b6 b17 (neg2 b3)
  have b153 : ¬ v 153 := u6x4 (d17569 v h) (neg2 b74) b151 b115 b33 b17
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b23 : ¬ v 23 := u3x1 (d20400 v h) (neg2 b39) (neg2 b34)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b235 : ¬ v 235 := u5x2 (d17279 v h) (neg2 b89) b51 b233 b234
  have b127 : v 127 := u5x1 h.g43.c5916 b23 b163 b55 b235
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b230 : ¬ v 230 := u4x1 (d17386 v h) b2 (neg2 b67) b331
  have b43 : v 43 := u5x2 h.g37.c4739 b6 (neg2 b127) (neg2 b199) b230
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d21351 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b76 : v 76 := u3x0 (d21350 v h) b6 (neg2 b78)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u4x1 (d21349 v h) (neg2 b76) b6 (neg2 b78)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d21352 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 76 ∨ v 20 ∨ v 27 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b189 : ¬ v 189 := u5x4 (d17221 v h) b33 (neg2 b82) b188 b187
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b3 : v 3 := u4x2 (d20548 v h) b17 (neg2 b75) (neg2 b76)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : v 77 := u7x5 (d18720 v h) b79 b80 (neg2 b5) (neg2 b6) b27 (neg2 b70)
  have b8 : v 8 := u5x0 h.g12.c1255 b10 (neg2 b70) b79 b80
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b235 : ¬ v 235 := u5x2 (d17275 v h) (neg2 b77) b27 b233 b234
  exact u7x7 (d21243 v h) b235 (neg2 b8) (neg2 b3) b163 b127 b20 b17

theorem d21353 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 20 ∨ v 27 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u4x2 (d20548 v h) b17 (neg2 b75) (neg2 b76)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b189 : ¬ v 189 := u5x4 (d17221 v h) b33 (neg2 b82) b188 b187
  have b5 : v 5 := u7x0 (d20546 v h) (neg2 b34) b160 b124 b196 b106 (neg2 b76)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b80 : v 80 := u5x0 (d21352 v h) (neg2 b76) b20 b27 (neg2 b78)
  have b31 : v 31 := u5x3 h.g14.c1696 b27 b73 (neg2 b78) (neg2 b80)
  have b77 : ¬ v 77 := u5x1 (d15012 v h) (neg2 b78) (neg2 b80) b27 b19
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b22 : v 22 := u5x2 h.g13.c1458 b20 b77 (neg2 b75) (neg2 b76)
  have b68 : v 68 := u5x4 h.g15.c1831 b33 b37 (neg2 b82) b39
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  exact u4x4 (d13565 v h) (neg2 b68) b4 b11 b2

theorem d21354 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 31 ∨ v 33 ∨ v 106 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b21 : v 21 := u5x1 (d12678 v h) b17 b68 b66 b106
  have b189 : ¬ v 189 := u4x3 (d17217 v h) b3 b188 b187
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g15.c1823 b33 b37 b66 b39 (neg2 b84)

theorem d21355 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 27 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1695 b27 b73 (neg2 b78) b76
  have b3 : v 3 := u5x0 (d21354 v h) (neg2 b31) b33 b106 (neg2 b78)
  have b74 : v 74 := u6x1 (d17857 v h) (neg2 b25) (neg2 b6) b76 b17 (neg2 b3)
  have b21 : v 21 := u4x0 (d16373 v h) (neg2 b75) b17 (neg2 b74)
  have b116 : v 116 := u4x0 (d17107 v h) b115 (neg2 b74) b17
  have b189 : ¬ v 189 := u5x2 (d17777 v h) (neg2 b75) b33 (neg2 b74) b17
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g15.c1823 b33 b37 b66 b39 (neg2 b84)

theorem d21356 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b76 : v 76 := u3x0 (d21355 v h) b27 (neg2 b78)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b152 : ¬ v 152 := u3x0 h.g25.c3452 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b20 : v 20 := u4x1 (d21353 v h) (neg2 b76) b27 (neg2 b78)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b33 : ¬ v 33 := u5x3 (d17522 v h) (neg2 b78) b115 b101 b116
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b153 : ¬ v 153 := u5x2 (d17167 v h) b33 (neg2 b82) b152 b151
  have b189 : ¬ v 189 := u5x4 (d17221 v h) b33 (neg2 b82) b188 b187
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d21357 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 76 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b75 : ¬ v 75 := u4x1 (d20548 v h) b17 b3 (neg2 b76)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b21 : v 21 := u5x1 h.g12.c1338 b17 (neg2 b74) b67 (neg2 b76)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b68 : v 68 := u6x2 (d20422 v h) (neg2 b34) b67 b17 b33 b66
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b42 : v 42 := u7x3 (d20970 v h) b3 b10 (neg2 b9) (neg2 b68) b2 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  exact u3x3 h.g23.c3214 (neg2 b115) (neg2 b87) b41

theorem d21358 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b189 : v 189 := u3x0 (d21357 v h) (neg2 b76) (neg2 b78)
  have b33 : v 33 := u4x0 (d17918 v h) (neg2 b189) (neg2 b76) b17
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : v 49 := u3x2 h.g23.c3215 (neg2 b115) (neg2 b91)
  exact u4x4 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b49) (neg2 b50)

theorem d21359 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 110 ∨ v 75 ∨ v 189 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u6x1 (d20422 v h) (neg2 b34) b68 b17 b33 b66
  have b8 : ¬ v 8 := u9x0 (d20933 v h) (neg2 b5) (neg2 b70) b68 b3 b110 b112 b189 (neg2 b6)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d21360 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b250 : ¬ v 250 := u3x0 h.g32.c4083 (neg2 b78) b31
  have b178 : ¬ v 178 := u3x0 h.g27.c3619 (neg2 b78) b31
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b22 : ¬ v 22 := u3x1 (d20399 v h) (neg2 b38) (neg2 b34)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b116 : ¬ v 116 := u5x0 (d21359 v h) b110 b75 b189 (neg2 b78)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b68 : v 68 := u5x4 h.g12.c1346 b17 b21 b22 b67
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b13 : v 13 := u5x1 (d16820 v h) (neg2 b68) b250 b178 b214
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  have b15 : v 15 := u4x0 (d19517 v h) b40 b189 b153
  have b37 : v 37 := u5x1 h.g15.c1818 b33 b66 b67 b40
  have b23 : ¬ v 23 := u4x2 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b24)
  have b9 : ¬ v 9 := u4x0 h.g1.c107 (neg2 b11) (neg2 b37) (neg2 b38)
  have b80 : v 80 := u5x4 h.g13.c1505 b20 b21 (neg2 b74) b23
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b77 : ¬ v 77 := u5x4 (d15062 v h) b23 b31 (neg2 b74) (neg2 b80)
  have b79 : ¬ v 79 := u7x0 (d21311 v h) b136 b171 b207 b243 b29 (neg2 b78)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d21361 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 189 ∨ v 20 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u5x0 (d21360 v h) b21 b189 b20 (neg2 b78)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21362 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 10 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b156 : v 156 := u6x1 (d18890 v h) (neg2 b68) b71 b2 b3 (neg2 b70)
  have b42 : v 42 := u7x3 (d20970 v h) b3 b10 (neg2 b9) (neg2 b68) b2 (neg2 b115)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  exact u3x3 h.g23.c3214 (neg2 b115) (neg2 b87) b41

theorem d21363 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 20 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b21 : v 21 := u4x0 (d21361 v h) b189 b20 (neg2 b78)
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b115 : ¬ v 115 := u5x0 (d21362 v h) b10 (neg2 b9) b37 (neg2 b78)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b14 : v 14 := u5x3 h.g10.c1099 b3 b10 (neg2 b70) b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1096 b3 b10 (neg2 b70) b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b228 : ¬ v 228 := u3x0 h.g31.c3939 (neg2 b67) b2
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b157 : v 157 := u9x1 (d18074 v h) b2 b153 (neg2 b70) (neg2 b39) (neg2 b14) b156 b154 b189
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b46 : v 46 := u6x3 (d13329 v h) b3 b10 b42 b71 b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g40.c5251 b10 b37 b45 b194 b230

theorem d21364 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 189 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b67 : ¬ v 67 := u2x1 (d16348 v h) (neg2 b187)
  have b34 : ¬ v 34 := u6x0 (d20422 v h) b67 b68 b17 b33 b66
  have b50 : v 50 := u4x1 (d19498 v h) b34 (neg2 b158) b2
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b53 : ¬ v 53 := u3x0 (d20397 v h) (neg2 b50) (neg2 b21)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d21365 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b19 : ¬ v 19 := u3x2 (d20407 v h) (neg2 b26) (neg2 b27)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b21 : v 21 := u9x0 (d21098 v h) b310 b338 (neg2 b244) b339 b311 b337 b309 b73
  have b116 : ¬ v 116 := u3x0 (d21364 v h) (neg2 b189) (neg2 b78)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b75 : ¬ v 75 := u3x1 h.g23.c3212 (neg2 b115) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3678 (neg2 b83) b33
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b106 : v 106 := u3x1 (d17353 v h) b73 b107
  have b68 : ¬ v 68 := u2x0 (d16352 v h) (neg2 b188)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b34 : ¬ v 34 := u6x0 (d20422 v h) b67 b68 b17 b33 b66
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b23 : v 23 := u9x5 (d11096 v h) (neg2 b163) b311 b346 b309 (neg2 b83) b19 (neg2 b74) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b14 : ¬ v 14 := u4x1 h.g2.c220 (neg2 b10) (neg2 b21) (neg2 b23)
  have b252 : v 252 := u4x0 (d17034 v h) (neg2 b83) b346 b345
  exact u3x3 h.g49.c6824 (neg2 b308) (neg2 b252) b14

theorem d21366 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b189 : ¬ v 189 := u2x0 (d21365 v h) (neg2 b78)
  have b20 : v 20 := u3x1 (d21363 v h) b189 (neg2 b78)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b37 : ¬ v 37 := u3x2 (d20423 v h) (neg2 b34) (neg2 b21)
  exact u6x6 (d20591 v h) b153 b189 b37 b36 (neg2 b21) (neg2 b20)

theorem d21367 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b21 : ¬ v 21 := u2x0 (d21366 v h) (neg2 b78)
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : ¬ v 189 := u2x0 (d21365 v h) (neg2 b78)
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b20 : v 20 := u3x1 (d21363 v h) b189 (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b75 : v 75 := u5x2 (d21359 v h) (neg2 b116) b110 b189 (neg2 b78)
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d21368 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected z)
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b2 : ¬ v 2 := u2x0 (d21342 v h) (neg2 b78)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b17 : ¬ v 17 := u3x1 (d20402 v h) (neg2 b26) (neg2 b25)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b6 : v 6 := u2x0 (d21351 v h) (neg2 b78)
  have b27 : v 27 := u2x0 (d21356 v h) (neg2 b78)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b76 : ¬ v 76 := u2x0 (d21358 v h) (neg2 b78)
  have b189 : ¬ v 189 := u2x0 (d21365 v h) (neg2 b78)
  have b34 : v 34 := u3x1 (d19729 v h) b2 b189
  have b20 : v 20 := u3x1 (d21363 v h) b189 (neg2 b78)
  have b36 : ¬ v 36 := u3x0 (d20414 v h) (neg2 b20) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b7 : v 7 := u4x0 (d19599 v h) b36 b189 b153
  have b21 : ¬ v 21 := u2x0 (d21366 v h) (neg2 b78)
  have b116 : ¬ v 116 := u2x0 (d21367 v h) (neg2 b78)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b74 : v 74 := u5x2 h.g16.c1927 b35 b73 (neg2 b83) b76
  have b24 : v 24 := u5x4 h.g12.c1339 b17 b21 (neg2 b74) b67
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21369 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 := by
  apply Classical.byContradiction
  intro rejected
  have b110 : v 110 := Classical.byContradiction (fun z => rejected z)
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d21372 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 157 ∨ v 156 ∨ v 76 ∨ v 77 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b41 : ¬ v 41 := u14x5 (d20773 v h) b20 b156 (neg2 b84) b106 b80 (neg2 b17) b153 b189 b78 (neg2 b2) b76 b6 b77
  exact u9x9 (d21004 v h) b41 b156 b157 (neg2 b2) b68 b78 b3 b80 b77

theorem d21373 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 197 ∨ v 125 ∨ v 19 ∨ ¬ v 73 ∨ v 27 ∨ v 266 ∨ v 124 ∨ v 196 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d21374 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 27 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b76 : ¬ v 76 := u9x4 (d19970 v h) b107 b124 b196 b266 b19 b27 b110 b106
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b80 : ¬ v 80 := u9x0 (d21373 v h) b197 b125 b19 (neg2 b73) b27 b266 b124 b196
  have b34 : ¬ v 34 := u6x0 (d20929 v h) b153 b78 (neg2 b2) b80 b189
  have b157 : v 157 := u12x1 (d21372 v h) b80 b156 b76 b77 (neg2 b116) b6 (neg2 b2) b189 b3 b20 (neg2 b17)
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d21376 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 175 ∨ v 247 ∨ v 211 ∨ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b175 : ¬ v 175 := fun z => rejected (Or.inr (Or.inl z))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b211 : ¬ v 211 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u7x7 (d11504 v h) b11 b210 b174 b246 b175 b211 b247

theorem d21377 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 11 ∨ ¬ v 30 ∨ v 156 ∨ v 157 ∨ ¬ v 116 ∨ v 21 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b23 : v 23 := u5x3 h.g13.c1497 b20 b21 b78 (neg2 b76)
  have b211 : ¬ v 211 := u3x0 h.g30.c3833 (neg2 b76) b22
  have b247 : ¬ v 247 := u3x0 h.g32.c4065 (neg2 b76) b22
  have b175 : ¬ v 175 := u3x0 h.g27.c3601 (neg2 b76) b22
  have b67 : ¬ v 67 := u5x0 (d21376 v h) b175 b247 b211 b11
  have b41 : v 41 := u7x0 (d19020 v h) b68 b156 b67 b157 b3 b101
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d21378 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 10 ∨ v 76 ∨ v 22 ∨ v 156 ∨ ¬ v 5 ∨ v 157 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b23 : v 23 := u5x3 h.g13.c1514 b20 b21 b22 b80
  have b77 : v 77 := u12x4 (d21372 v h) b80 b157 b156 b76 (neg2 b116) b6 (neg2 b2) b189 b3 b20 (neg2 b17)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b47 : ¬ v 47 := u3x1 (d20388 v h) (neg2 b42) (neg2 b23)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g18.c2318 b43 b45 (neg2 b86) b47 b76

theorem d21379 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 136 ∨ v 171 ∨ v 207 ∨ v 243 ∨ v 206 ∨ v 242 ∨ v 170 ∨ ¬ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b244 : ¬ v 244 := u5x2 (d17290 v h) (neg2 b66) b9 b243 b242
  have b208 : ¬ v 208 := u5x2 (d17242 v h) (neg2 b66) b9 b207 b206
  have b172 : ¬ v 172 := u5x3 (d17186 v h) (neg2 b66) b9 b171 b170
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21382 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 153 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b23 : ¬ v 23 := u5x0 (d20736 v h) (neg2 b34) b153 b189 (neg2 b2)
  have b24 : v 24 := u5x4 h.g13.c1498 b20 b21 b78 b23
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : ¬ v 40 := u3x2 (d20424 v h) (neg2 b34) (neg2 b24)
  exact u4x4 (d19517 v h) b15 b40 b189 b153

theorem d21383 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 369 ∨ v 81 ∨ ¬ v 38 ∨ ¬ v 30 ∨ ¬ v 80 ∨ v 79 ∨ ¬ v 75 ∨ v 27 ∨ ¬ v 84 ∨ v 266 ∨ v 124 ∨ v 196 ∨ v 34 ∨ ¬ v 158 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b77 : ¬ v 77 := u6x0 (d17228 v h) b27 b196 (neg2 b199) b198 b197
  have b240 : v 240 := u5x4 h.g36.c4591 b26 b34 (neg2 b158) b204
  have b36 : v 36 := u5x0 h.g16.c2006 b77 b78 b79 (neg2 b84)
  have b28 : v 28 := u6x1 (d17079 v h) (neg2 b240) b371 b369 (neg2 b80) b370
  exact u4x4 h.g6.c524 (neg2 b28) (neg2 b30) (neg2 b36) (neg2 b38)

theorem d21384 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b107 : v 107 := u9x0 (d21374 v h) b27 (neg2 b116) b6 (neg2 b2) b189 b3 b20 (neg2 b17)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b80 : v 80 := u5x4 h.g13.c1493 b20 b21 b78 (neg2 b75)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b33 : ¬ v 33 := u7x6 (d16240 v h) b72 b69 b71 b34 b26 (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b19 : v 19 := u17x0 (d21383 v h) b369 b81 (neg2 b38) (neg2 b30) (neg2 b80) b79 (neg2 b75) b27 (neg2 b84) b266 b124 b196 b34 (neg2 b158) b20 b26
  have b5 : ¬ v 5 := u3x1 (d20417 v h) (neg2 b19) (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c410 (neg2 b19) (neg2 b24) (neg2 b35) (neg2 b40)

theorem d21385 (v : Nat → Prop) (h : Inputs v) : v 154 ∨ v 118 ∨ ¬ v 80 ∨ ¬ v 10 ∨ v 76 ∨ ¬ v 79 ∨ ¬ v 5 ∨ v 75 ∨ v 157 ∨ ¬ v 2 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : ¬ v 154 := fun z => rejected (Or.inl z)
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g18.c2312 b43 b45 (neg2 b86) b75 b76

theorem d21386 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b27 : v 27 := u9x0 (d21384 v h) (neg2 b116) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x0 (d20459 v h) b107 b106 b110 (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : v 38 := u4x1 (d19538 v h) b11 b189 b153
  have b76 : ¬ v 76 := u10x0 (d21377 v h) b11 (neg2 b30) b156 b157 (neg2 b116) b21 b3 b20 (neg2 b17)
  have b33 : ¬ v 33 := u4x2 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b38)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b80 : v 80 := u15x0 (d21378 v h) (neg2 b10) b76 b22 b156 (neg2 b5) b157 (neg2 b116) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b154 : v 154 := u12x0 (d21385 v h) b118 (neg2 b80) (neg2 b10) b76 (neg2 b79) (neg2 b5) b75 b157 (neg2 b2) b3 b26
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : v 43 := u4x3 (d17358 v h) b106 b107 (neg2 b85)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d21387 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 107 ∨ ¬ v 27 ∨ v 72 ∨ ¬ v 2 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u5x5 h.g17.c2189 b42 b69 b46 (neg2 b87) b72

theorem d21388 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 48 ∨ v 16 ∨ ¬ v 42 ∨ ¬ v 4 ∨ v 15 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b10 : v 10 := u5x1 h.g12.c1248 b8 b78 b79 b16
  have b45 : v 45 := u5x1 h.g18.c2386 b44 b78 b79 b48
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d21389 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b27 : v 27 := u9x0 (d21384 v h) (neg2 b116) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b75 : v 75 := u9x0 (d21386 v h) (neg2 b116) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b107 : v 107 := u5x1 (d20459 v h) b111 b106 b110 (neg2 b2)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b41 : ¬ v 41 := u7x0 (d16843 v h) (neg2 b30) b69 b71 (neg2 b25) (neg2 b17) b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b35 : ¬ v 35 := u4x2 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b38)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b5 : v 5 := u4x0 (d19535 v h) b35 b189 b153
  have b87 : ¬ v 87 := u8x0 (d21387 v h) (neg2 b5) (neg2 b30) (neg2 b107) (neg2 b27) b72 (neg2 b2) b69
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b67 : v 67 := u7x3 (d19020 v h) b41 b68 b156 b157 b3 b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b16 : ¬ v 16 := u3x1 (d20392 v h) (neg2 b24) (neg2 b4)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u5x5 (d11798 v h) (neg2 b67) b182 b254 b218 b15

theorem d21390 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 27 ∨ ¬ v 83 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b76 : ¬ v 76 := u9x4 (d19970 v h) b107 b124 b196 b266 b19 b27 b110 b106
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b80 : ¬ v 80 := u9x0 (d21373 v h) b197 b125 b19 (neg2 b73) b27 b266 b124 b196
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b37 : ¬ v 37 := u9x2 (d20751 v h) (neg2 b70) (neg2 b36) (neg2 b39) b75 b80 b76 b6 b77
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b74 : v 74 := u5x2 h.g16.c1981 b35 b37 (neg2 b83) b76
  have b38 : v 38 := u5x2 h.g16.c1999 b35 b37 (neg2 b83) b76
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b22 : ¬ v 22 := u4x0 h.g5.c418 (neg2 b23) (neg2 b38) (neg2 b39)
  have b11 : ¬ v 11 := u4x1 h.g1.c104 (neg2 b7) (neg2 b36) (neg2 b38)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b267 : ¬ v 267 := u10x0 (d21125 v h) b35 b34 b168 b20 (neg2 b158) (neg2 b5) b27 b26 (neg2 b2)
  have b12 : ¬ v 12 := u4x0 h.g3.c278 (neg2 b14) (neg2 b38) (neg2 b39)
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u4x3 (d17365 v h) b266 b267 b20
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b235 : v 235 := u5x4 h.g40.c5314 b21 b37 b163 b199
  exact u6x6 (d16975 v h) b19 (neg2 b235) b310 (neg2 b74) b311 b309

theorem d21391 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b116 : ¬ v 116 := u8x0 (d21389 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b75 : v 75 := u10x0 (d21390 v h) b27 (neg2 b83) b6 (neg2 b2) b21 b189 b3 b20 b26
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b80 : v 80 := u5x4 h.g13.c1493 b20 b21 b78 (neg2 b75)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b107 : v 107 := u5x1 (d20459 v h) b111 b106 b110 (neg2 b2)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b369 : ¬ v 369 := u2x0 h.g54.c7324 b148
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b19 : ¬ v 19 := u4x0 h.g4.c410 (neg2 b24) (neg2 b35) (neg2 b40)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b89 : v 89 := u5x0 (d17225 v h) b196 (neg2 b199) b198 b197
  have b235 : ¬ v 235 := u6x1 (d17078 v h) b27 b371 b369 (neg2 b80) b370
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b54 : v 54 := u5x3 h.g42.c5591 b22 b127 b163 b235
  exact u4x4 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49) (neg2 b54)

theorem d21392 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 197 ∨ v 28 ∨ v 341 ∨ v 81 ∨ ¬ v 79 ∨ ¬ v 73 ∨ v 19 ∨ ¬ v 27 ∨ v 6 ∨ v 129 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b132 : ¬ v 132 := u5x4 (d17120 v h) b81 b131 b130 b129
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b271 : v 271 := u4x1 (d17377 v h) b132 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b230 : ¬ v 230 := u6x1 (d17033 v h) b26 (neg2 b79) b341 b342 b343
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d21394 (v : Nat → Prop) (h : Inputs v) : v 157 ∨ v 41 ∨ ¬ v 10 ∨ v 13 ∨ v 156 ∨ v 67 ∨ ¬ v 2 ∨ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : ¬ v 157 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b68 : v 68 := u7x1 (d19020 v h) b41 b156 b67 b157 b3 b101
  have b4 : v 4 := u6x0 (d16889 v h) (neg2 b70) b157 b156 (neg2 b158) b154
  have b14 : ¬ v 14 := u6x0 (d19454 v h) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  exact u5x5 (d16816 v h) (neg2 b68) b13 b180 b214 b250

theorem d21395 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 41 ∨ ¬ v 10 ∨ v 13 ∨ ¬ v 2 ∨ v 189 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : v 4 := u5x1 (d19635 v h) (neg2 b72) b41 b3 (neg2 b70)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  exact u6x6 (d19454 v h) (neg2 b14) b189 (neg2 b4) (neg2 b2) (neg2 b10) b153

theorem d21396 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 30 ∨ v 72 ∨ v 41 ∨ v 71 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b62 : v 62 := u5x2 h.g20.c2836 b58 b69 b71 b72
  have b57 : v 57 := u4x1 (d16876 v h) b58 b41 b3
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d21397 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 10 ∨ ¬ v 23 ∨ v 80 ∨ ¬ v 73 ∨ ¬ v 115 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b157 : v 157 := u9x0 (d21394 v h) b41 (neg2 b10) b13 b156 b67 (neg2 b2) b189 b3
  have b72 : ¬ v 72 := u7x0 (d21395 v h) b41 (neg2 b10) b13 (neg2 b2) b189 b3
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b4 : v 4 := u8x7 (d16475 v h) (neg2 b58) (neg2 b157) b3 (neg2 b25) b26 b34 (neg2 b73)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  have b61 : ¬ v 61 := u4x3 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58)
  exact u5x5 h.g21.c3040 b60 b61 b78 b63 b80

theorem d21398 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 81 ∨ v 75 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b111 : v 111 := u5x0 (d20459 v h) b107 b106 b110 (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b116 : ¬ v 116 := u8x0 (d21389 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b36 : v 36 := u3x2 h.g22.c3180 (neg2 b111) (neg2 b83)
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b27 : v 27 := u8x0 (d21391 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b76 : ¬ v 76 := u14x0 (d21392 v h) b197 b28 b341 b81 (neg2 b79) (neg2 b73) b19 (neg2 b27) b6 b129 b3 b20 b26
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b41 : v 41 := u11x0 (d21397 v h) (neg2 b10) (neg2 b23) b80 (neg2 b73) (neg2 b115) b34 (neg2 b2) b189 b3 b26
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b72 : v 72 := u8x0 (d15173 v h) (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)
  have b85 : ¬ v 85 := u4x2 (d17358 v h) b106 b107 b43
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b4 : ¬ v 4 := u3x2 (d20420 v h) (neg2 b23) (neg2 b14)
  exact u7x7 (d20057 v h) b4 b120 b156 b118 (neg2 b72) b154 (neg2 b70)

theorem d21400 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 107 ∨ ¬ v 27 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b43 : v 43 := u4x3 (d17358 v h) b106 b107 (neg2 b85)
  exact u4x4 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41) (neg2 b43)

theorem d21401 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 75 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b27 : v 27 := u8x0 (d21391 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b85 : ¬ v 85 := u4x0 (d21400 v h) b107 (neg2 b27) b106
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b111 : v 111 := u5x0 (d20459 v h) b107 b106 b110 (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b116 : ¬ v 116 := u8x0 (d21389 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b80 : v 80 := u10x0 (d21398 v h) b81 b75 b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b4 : v 4 := u7x0 (d15391 v h) (neg2 b80) (neg2 b70) b118 (neg2 b79) b26 b154
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b14 : ¬ v 14 := u3x1 (d20420 v h) (neg2 b23) (neg2 b4)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b41 : ¬ v 41 := u3x1 (d20384 v h) (neg2 b42) (neg2 b17)
  have b68 : v 68 := u8x5 (d18967 v h) b67 b41 (neg2 b42) (neg2 b86) (neg2 b4) b3 (neg2 b70)
  exact u5x5 (d16816 v h) (neg2 b68) b13 b180 b214 b250

theorem d21402 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b27 : v 27 := u8x0 (d21391 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b111 : v 111 := u5x0 (d20459 v h) b107 b106 b110 (neg2 b2)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b85 : ¬ v 85 := u4x0 (d21400 v h) b107 (neg2 b27) b106
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b23 : ¬ v 23 := u9x0 (d21401 v h) b75 b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b80 : v 80 := u5x4 h.g13.c1469 b20 (neg2 b73) b78 b23
  have b24 : v 24 := u5x4 h.g13.c1498 b20 b21 b78 b23
  have b76 : ¬ v 76 := u5x4 h.g13.c1497 b20 b21 b78 b23
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b118 : v 118 := u12x1 (d21385 v h) b154 (neg2 b80) (neg2 b10) b76 (neg2 b79) (neg2 b5) b75 b157 (neg2 b2) b3 b26
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  exact u2x2 (d7928 v h) (neg2 b81) b33

theorem d21403 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b116 : ¬ v 116 := u8x0 (d21389 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b27 : v 27 := u8x0 (d21391 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b75 : v 75 := u8x0 (d21402 v h) b6 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b80 : v 80 := u5x4 h.g13.c1493 b20 b21 b78 (neg2 b75)
  have b107 : v 107 := u5x1 (d20459 v h) b111 b106 b110 (neg2 b2)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b35 : v 35 := u3x2 h.g22.c3147 (neg2 b107) (neg2 b83)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b11 : v 11 := u4x0 (d19538 v h) b38 b189 b153
  have b84 : ¬ v 84 := u5x4 h.g15.c1862 b34 b69 b38 b71
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b5 : ¬ v 5 := u4x0 h.g0.c72 (neg2 b11) (neg2 b27) (neg2 b30)
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  exact u10x10 (d16293 v h) b5 b19 b126 b162 b234 b198 b160 b196 b124 b106

theorem d21404 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 235 ∨ v 127 ∨ v 77 ∨ ¬ v 5 ∨ v 106 ∨ v 13 ∨ v 27 ∨ ¬ v 6 ∨ v 3 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b43 : v 43 := u8x4 (d18718 v h) b80 b78 (neg2 b6) b27 b77 (neg2 b70) b106
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  exact u9x9 (d15149 v h) b78 b27 b204 (neg2 b14) b77 b168 b80 (neg2 b5) (neg2 b6)

theorem d21405 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ v 81 ∨ ¬ v 76 ∨ v 27 ∨ v 107 ∨ ¬ v 6 ∨ v 82 ∨ ¬ v 2 ∨ v 21 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b23 : v 23 := u5x3 h.g13.c1497 b20 b21 b78 (neg2 b76)
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b79 : v 79 := u5x3 h.g13.c1491 b20 b21 b78 (neg2 b76)
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b80 : v 80 := u11x0 (d21404 v h) b235 b127 b77 (neg2 b5) b106 b13 b27 (neg2 b6) b3 b20
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b43 : v 43 := u10x1 (d16167 v h) b107 b27 b110 b106 (neg2 b70) b4 b26 (neg2 b80) b118
  have b154 : v 154 := u7x6 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b163 : ¬ v 163 := u6x2 (d17173 v h) b19 (neg2 b73) b161 b162 b160
  have b72 : v 72 := u5x4 h.g17.c2219 b42 (neg2 b85) b46 b47
  have b54 : v 54 := u5x3 h.g42.c5609 b22 b127 b46 b235
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  exact u4x4 h.g4.c331 (neg2 b10) (neg2 b12) (neg2 b53) (neg2 b54)

theorem d21406 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 8 ∨ v 4 ∨ v 80 ∨ ¬ v 79 ∨ v 34 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  exact u8x8 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)

theorem d21407 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 71 ∨ v 127 ∨ v 19 ∨ v 4 ∨ v 80 ∨ v 196 ∨ ¬ v 74 ∨ ¬ v 23 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ ¬ v 2 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b163 : ¬ v 163 := u6x1 (d17895 v h) b19 b161 b85 (neg2 b74) (neg2 b76)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b63 : ¬ v 63 := u3x2 (d20418 v h) (neg2 b58) (neg2 b23)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b77 : v 77 := u5x1 h.g21.c2986 b60 b78 b63 b80
  exact u6x6 (d17228 v h) (neg2 b77) b27 b196 (neg2 b199) b198 b197

theorem d21408 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 80 ∨ v 196 ∨ ¬ v 74 ∨ ¬ v 23 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b116 : ¬ v 116 := u8x0 (d21406 v h) b8 b4 b80 (neg2 b79) b34 b3 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b41 : v 41 := u15x0 (d21407 v h) b71 b127 b19 b4 b80 b196 (neg2 b74) (neg2 b23) (neg2 b79) (neg2 b76) b27 (neg2 b2) b3 b26
  have b72 : v 72 := u8x0 (d15173 v h) (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x2 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b39)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d21409 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 39 ∨ ¬ v 23 ∨ ¬ v 79 ∨ ¬ v 76 ∨ v 27 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b19 : v 19 := u5x0 (d17743 v h) b5 b27 (neg2 b76) (neg2 b79)
  exact u4x4 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35) (neg2 b39)

theorem d21410 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 27 ∨ v 107 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u5x3 h.g13.c1491 b20 b21 b78 (neg2 b76)
  have b23 : v 23 := u5x3 h.g13.c1497 b20 b21 b78 (neg2 b76)
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : v 106 := u12x0 (d21405 v h) b81 (neg2 b76) b27 b107 (neg2 b6) b82 (neg2 b2) b21 b3 b20 (neg2 b17)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b5 : v 5 := u8x0 (d21409 v h) (neg2 b39) (neg2 b23) (neg2 b79) (neg2 b76) b27 b189 b153
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b94 : ¬ v 94 := u5x0 (d15373 v h) (neg2 b106) (neg2 b2) b101 (neg2 b5)
  have b80 : v 80 := u14x1 (d21408 v h) (neg2 b5) b196 (neg2 b74) (neg2 b23) (neg2 b79) (neg2 b76) b27 (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3286 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b154 : v 154 := u7x6 (d15391 v h) b4 (neg2 b80) (neg2 b70) b118 (neg2 b79) b26
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b252 : ¬ v 252 := u4x1 (d17305 v h) b13 b251 b250
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b343 : v 343 := u5x4 (d17027 v h) b252 (neg2 b79) b341 b342
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b199 : ¬ v 199 := u3x1 h.g52.c7111 (neg2 b343) b27
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  have b235 : v 235 := u5x4 h.g42.c5603 b22 b127 b46 b199
  have b57 : ¬ v 57 := u4x2 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b62)
  have b93 : v 93 := u4x0 (d17273 v h) (neg2 b235) b233 b234
  exact u2x2 (d7931 v h) (neg2 b93) b57

theorem d21411 (v : Nat → Prop) (h : Inputs v) : v 106 ∨ ¬ v 7 ∨ v 80 ∨ v 27 ∨ v 107 ∨ ¬ v 6 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : ¬ v 106 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b51 : v 51 := u5x3 h.g38.c4834 b27 b35 b168 b59
  exact u7x7 (d12263 v h) (neg2 b51) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)

theorem d21412 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 8 ∨ v 4 ∨ v 34 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b240 : v 240 := u5x4 h.g36.c4594 b26 b34 (neg2 b158) (neg2 b194)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  exact u6x6 (d16969 v h) b4 (neg2 b158) b308 b305 b307 (neg2 b70)

theorem d21413 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 194 ∨ v 71 ∨ v 4 ∨ ¬ v 79 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b72 : ¬ v 72 := u5x0 (d19635 v h) b4 b41 b3 (neg2 b70)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b58 : ¬ v 58 := u3x0 (d20381 v h) (neg2 b57) (neg2 b17)
  exact u6x6 (d21396 v h) b58 (neg2 b30) b72 b41 b71 b3

theorem d21414 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 13 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b116 : ¬ v 116 := u8x0 (d21406 v h) b8 b4 b80 (neg2 b79) b34 b3 (neg2 b17)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b41 : v 41 := u7x0 (d21413 v h) b194 b71 b4 (neg2 b79) b3 (neg2 b17)
  have b72 : v 72 := u8x0 (d15173 v h) (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b41) (neg2 b25)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x2 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b39)
  exact u4x4 (d19537 v h) b37 b9 b153 b189

theorem d21415 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 27 ∨ v 107 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b33 : ¬ v 33 := u4x2 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b39)
  have b106 : v 106 := u7x0 (d21411 v h) (neg2 b7) b80 b27 b107 (neg2 b6) b3
  have b5 : ¬ v 5 := u10x0 (d21414 v h) b13 (neg2 b79) b80 (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b19 : ¬ v 19 := u4x0 h.g4.c409 (neg2 b23) (neg2 b35) (neg2 b39)
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b68 : ¬ v 68 := u5x0 (d18124 v h) b5 (neg2 b79) b27 b19
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b67 : v 67 := u7x2 (d8760 v h) b68 b66 b3 (neg2 b6) b33 (neg2 b35)
  have b4 : ¬ v 4 := u6x2 (d19450 v h) (neg2 b6) b189 (neg2 b2) (neg2 b10) b153
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  exact u8x8 (d21406 v h) (neg2 b116) b8 b4 b80 (neg2 b79) b34 b3 (neg2 b17)

theorem d21416 (v : Nat → Prop) (h : Inputs v) : v 111 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 80 ∨ v 27 ∨ v 75 ∨ ¬ v 6 ∨ v 34 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b111 : ¬ v 111 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b41 : ¬ v 41 := u8x5 (d15197 v h) b71 b72 (neg2 b77) b26 b69 (neg2 b25) (neg2 b17)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b58 : v 58 := u6x0 (d21396 v h) (neg2 b30) b72 b41 b71 b3
  exact u3x3 (d20381 v h) (neg2 b58) (neg2 b57) (neg2 b17)

theorem d21417 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 80 ∨ v 27 ∨ v 75 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b111 : v 111 := u10x0 (d21416 v h) b4 (neg2 b5) (neg2 b80) b27 b75 (neg2 b6) b34 b3 (neg2 b17)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b81 : ¬ v 81 := u3x1 h.g25.c3463 (neg2 b154) b34
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b10 : ¬ v 10 := u5x3 (d19442 v h) (neg2 b6) (neg2 b12) b189 b3
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b68 : v 68 := u5x4 h.g10.c1096 b3 b10 (neg2 b70) (neg2 b71)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d21418 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 66 ∨ ¬ v 35 ∨ v 157 ∨ v 76 ∨ v 112 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b24 : v 24 := u5x4 h.g13.c1492 b20 b21 b78 b79
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b33 : ¬ v 33 := u4x2 (d11400 v h) b76 b73 (neg2 b25)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b4 : ¬ v 4 := u6x2 (d19450 v h) (neg2 b6) b189 (neg2 b2) (neg2 b10) b153
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d21419 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 75 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b76 : ¬ v 76 := u9x0 (d21410 v h) b27 b107 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b80 : v 80 := u9x0 (d21415 v h) b27 b107 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b5 : ¬ v 5 := u10x0 (d21417 v h) (neg2 b80) b27 b75 (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b106 : v 106 := u3x1 (d17352 v h) b5 b107
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b22 : ¬ v 22 := u3x1 (d20398 v h) (neg2 b11) (neg2 b2)
  have b79 : v 79 := u13x0 (d21418 v h) b66 (neg2 b35) b157 b76 b112 (neg2 b6) (neg2 b2) b21 b189 b3 b20 b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b19 : v 19 := u5x4 (d18143 v h) (neg2 b80) (neg2 b79) b5 b27
  have b199 : ¬ v 199 := u5x2 (d17224 v h) b5 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17272 v h) b5 b233 b234
  have b4 : ¬ v 4 := u3x0 (d20419 v h) (neg2 b6) (neg2 b19)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  exact u2x2 (d7929 v h) (neg2 b85) b41

theorem d21420 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 27 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b79 : v 79 := u5x3 h.g13.c1490 b20 b21 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u3x1 (d20389 v h) (neg2 b23) (neg2 b2)
  have b39 : v 39 := u4x1 (d19536 v h) b13 b189 b153
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b5 : ¬ v 5 := u10x0 (d21414 v h) b13 (neg2 b79) b80 (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b83 : ¬ v 83 := u8x4 (d12339 v h) b72 b34 (neg2 b79) b26 (neg2 b27) (neg2 b35) b69
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b4 : ¬ v 4 := u6x2 (d19450 v h) (neg2 b6) b189 (neg2 b2) (neg2 b10) b153
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b8 : v 8 := u8x1 (d21406 v h) (neg2 b116) b4 b80 (neg2 b79) b34 b3 (neg2 b17)
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d21421 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 80 ∨ ¬ v 27 ∨ v 75 ∨ v 129 ∨ ¬ v 2 ∨ v 21 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b193 : ¬ v 193 := u3x0 h.g28.c3718 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  have b106 : v 106 := u5x2 (d20459 v h) b111 b107 b110 (neg2 b2)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b73 : ¬ v 73 := u5x1 (d17375 v h) b20 b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b190 : ¬ v 190 := u3x0 h.g28.c3694 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b71 : ¬ v 71 := u5x3 (d16636 v h) b4 b154 b157 b3
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b203 : ¬ v 203 := u3x0 h.g29.c3784 (neg2 b80) b28
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b44 : v 44 := u12x1 (d20099 v h) (neg2 b87) (neg2 b158) b203 b239 b131 b237 b129 b201 b28 (neg2 b77) b26
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b41 : v 41 := u10x2 (d18993 v h) b42 (neg2 b87) b4 b190 b226 b193 b229 b3 (neg2 b70)
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d21422 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 80 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b129 : ¬ v 129 := u2x0 h.g24.c3300 b82
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b79 : v 79 := u12x0 (d21421 v h) b4 (neg2 b5) (neg2 b80) (neg2 b27) b75 b129 (neg2 b2) b21 b3 b20 b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b29 : ¬ v 29 := u5x4 (d19322 v h) (neg2 b30) (neg2 b27) b189 b153
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b106 : v 106 := u4x3 (d21400 v h) (neg2 b85) b107 (neg2 b27)
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b172 : ¬ v 172 := u5x3 (d17190 v h) (neg2 b74) b21 b171 b170
  have b244 : ¬ v 244 := u5x2 (d17293 v h) (neg2 b74) b21 b243 b242
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21423 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 66 ∨ ¬ v 35 ∨ v 157 ∨ v 112 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b76 : ¬ v 76 := u5x4 h.g13.c1491 b20 b21 b78 b79
  exact u13x13 (d21418 v h) b79 b66 (neg2 b35) b157 b76 b112 (neg2 b6) (neg2 b2) b21 b189 b3 b20 b26

theorem d21424 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b27 : v 27 := u8x0 (d21419 v h) b75 (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b80 : v 80 := u8x0 (d21420 v h) (neg2 b27) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b5 : ¬ v 5 := u11x0 (d21422 v h) (neg2 b80) (neg2 b27) b75 (neg2 b6) (neg2 b2) b21 b189 b3 b20 b26
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b106 : v 106 := u3x1 (d17352 v h) b5 b107
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b79 : v 79 := u12x0 (d21423 v h) b66 (neg2 b35) b157 b112 (neg2 b6) (neg2 b2) b21 b189 b3 b20 b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b29 : ¬ v 29 := u5x4 (d19322 v h) (neg2 b30) (neg2 b27) b189 b153
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b134 : ¬ v 134 := u3x0 h.g24.c3337 (neg2 b79) b29
  have b135 : ¬ v 135 := u3x0 h.g24.c3345 (neg2 b80) b29
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b171 : ¬ v 171 := u3x0 h.g27.c3577 (neg2 b80) b29
  have b172 : ¬ v 172 := u5x3 (d17190 v h) (neg2 b74) b21 b171 b170
  have b244 : ¬ v 244 := u5x2 (d17293 v h) (neg2 b74) b21 b243 b242
  have b208 : ¬ v 208 := u5x2 (d17245 v h) (neg2 b74) b21 b207 b206
  have b136 : ¬ v 136 := u4x1 (d17128 v h) b82 b135 b134
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d21425 (v : Nat → Prop) (h : Inputs v) : v 107 ∨ v 127 ∨ v 162 ∨ v 198 ∨ v 27 ∨ v 161 ∨ v 197 ∨ v 19 ∨ v 111 ∨ ¬ v 2 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : ¬ v 107 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u5x2 (d20459 v h) b111 b107 b110 (neg2 b2)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 (d16810 v h) (neg2 b106) b101
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : ¬ v 163 := u6x2 (d17172 v h) (neg2 b77) b27 b161 b162 b160
  have b266 : v 266 := u3x1 (d17361 v h) b127 b267
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d21426 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 8 ∨ v 4 ∨ v 34 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b307 : v 307 := u5x1 (d18693 v h) b4 (neg2 b230) b3 (neg2 b70)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  exact u3x3 h.g48.c6814 (neg2 b307) (neg2 b204) b8

theorem d21427 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 42 ∨ ¬ v 41 ∨ v 8 ∨ ¬ v 107 ∨ v 4 ∨ ¬ v 5 ∨ v 33 ∨ ¬ v 40 ∨ v 157 ∨ ¬ v 6 ∨ v 189 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b71 : v 71 := u7x0 (d19667 v h) b42 b72 (neg2 b41) b26 b69 (neg2 b25)
  have b10 : v 10 := u5x1 h.g10.c1096 b3 (neg2 b70) (neg2 b71) b68
  have b154 : v 154 := u5x1 (d16636 v h) b4 b157 (neg2 b71) b3
  have b12 : ¬ v 12 := u5x1 (d19442 v h) (neg2 b6) b189 (neg2 b10) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b77 : ¬ v 77 := u3x1 h.g25.c3462 (neg2 b154) b26
  have b16 : v 16 := u5x4 h.g11.c1215 b8 b77 b12 (neg2 b71)
  have b37 : v 37 := u7x0 (d19612 v h) b9 (neg2 b10) (neg2 b107) b188 b3 (neg2 b6)
  exact u4x4 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b37) (neg2 b40)

theorem d21428 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 107 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 40 ∨ ¬ v 80 ∨ ¬ v 24 ∨ ¬ v 6 ∨ v 34 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b116 : ¬ v 116 := u14x0 (d21427 v h) b42 (neg2 b41) b8 (neg2 b107) b4 (neg2 b5) b33 (neg2 b40) b157 (neg2 b6) b189 b3 b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b46 : v 46 := u5x2 h.g17.c2188 b42 b69 b71 b48
  exact u4x4 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41) (neg2 b46)

theorem d21429 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 125 ∨ v 161 ∨ v 197 ∨ ¬ v 5 ∨ ¬ v 80 ∨ v 111 ∨ ¬ v 24 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b107 : v 107 := u11x0 (d21425 v h) b127 b162 b198 b27 b161 b197 b19 b111 (neg2 b2) b101
  have b8 : v 8 := u12x0 (d21428 v h) (neg2 b107) b4 (neg2 b5) (neg2 b40) (neg2 b80) (neg2 b24) (neg2 b6) b34 b189 b3 (neg2 b17)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  exact u4x4 (d7900 v h) b79 b78 b15 b7

theorem d21430 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 27 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 40 ∨ ¬ v 80 ∨ v 202 ∨ v 238 ∨ v 111 ∨ ¬ v 24 ∨ ¬ v 6 ∨ v 34 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c70 (neg2 b5) (neg2 b7) (neg2 b27)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b107 : ¬ v 107 := u12x1 (d21428 v h) b8 b4 (neg2 b5) (neg2 b40) (neg2 b80) (neg2 b24) (neg2 b6) b34 b189 b3 (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b240 : ¬ v 240 := u6x2 (d17283 v h) (neg2 b77) b28 b239 b238 b237
  exact u5x5 h.g36.c4591 b26 b34 (neg2 b158) b204 b240

theorem d21431 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 80 ∨ v 202 ∨ v 238 ∨ v 111 ∨ ¬ v 24 ∨ ¬ v 75 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b19 : ¬ v 19 := u3x0 (d20417 v h) (neg2 b5) (neg2 b2)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b27 : v 27 := u14x0 (d21429 v h) b125 b161 b197 (neg2 b5) (neg2 b80) b111 (neg2 b24) (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b7 : ¬ v 7 := u15x0 (d21430 v h) (neg2 b27) b4 (neg2 b5) (neg2 b40) (neg2 b80) b202 b238 b111 (neg2 b24) (neg2 b6) b34 b189 b3 (neg2 b17)
  have b79 : v 79 := u4x0 (d7900 v h) b78 b15 b7
  have b67 : ¬ v 67 := u4x3 (d7903 v h) b78 b7 b15
  have b112 : v 112 := u4x3 (d17369 v h) b7 b110 b111
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b68 : ¬ v 68 := u3x1 h.g22.c3185 (neg2 b112) b7
  have b41 : v 41 := u7x0 (d19020 v h) b68 b156 b67 b157 b3 b101
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b71 : v 71 := u5x3 h.g17.c2188 b42 b69 b46 b48
  exact u6x6 (d19679 v h) b12 b46 (neg2 b71) b4 b122 b3

theorem d21432 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 21 ∨ v 189 ∨ v 3 ∨ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u3x0 (d20402 v h) (neg2 b17) (neg2 b25)
  have b34 : ¬ v 34 := u6x0 (d21382 v h) (neg2 b2) b21 b189 b153 b20
  have b6 : v 6 := u7x0 (d21403 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b75 : v 75 := u7x0 (d21424 v h) (neg2 b2) b21 b189 b3 b20 (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b80 : v 80 := u5x4 h.g13.c1493 b20 b21 b78 (neg2 b75)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b15 : ¬ v 15 := u3x2 (d20393 v h) (neg2 b2) (neg2 b24)
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b40 : v 40 := u4x1 (d19517 v h) b15 b189 b153
  have b33 : ¬ v 33 := u4x2 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b40)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b5 : ¬ v 5 := u13x0 (d21431 v h) (neg2 b80) b202 b238 b111 (neg2 b24) (neg2 b75) (neg2 b6) b34 (neg2 b2) b189 b3 (neg2 b17)
  have b35 : v 35 := u4x1 (d19535 v h) b5 b189 b153
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b67 : ¬ v 67 := u5x0 (d11798 v h) b182 b254 b218 b15
  have b79 : ¬ v 79 := u6x0 (d18435 v h) b15 b218 b184 b254 b32
  have b10 : v 10 := u5x1 h.g10.c1095 b3 (neg2 b70) b67 b16
  have b7 : v 7 := u4x3 (d7900 v h) b79 b78 b15
  have b4 : ¬ v 4 := u6x2 (d19450 v h) (neg2 b6) b189 (neg2 b2) (neg2 b10) b153
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b9 : v 9 := u4x1 (d19537 v h) b37 b153 b189
  have b8 : ¬ v 8 := u4x2 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b10)
  have b194 : ¬ v 194 := u6x0 (d21412 v h) b8 b4 b34 b3 b26
  have b230 : ¬ v 230 := u6x0 (d21426 v h) b8 b4 b34 b3 b26
  have b77 : v 77 := u5x1 h.g11.c1194 b8 b78 b79 b16
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b42 : ¬ v 42 := u3x0 (d20384 v h) (neg2 b41) (neg2 b17)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b122 : v 122 := u5x1 h.g44.c6172 b16 b48 b194 b230
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b120 : v 120 := u6x4 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b118
  exact u3x3 h.g23.c3247 (neg2 b120) (neg2 b87) b42

theorem d21433 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 19 ∨ ¬ v 111 ∨ v 39 ∨ v 192 ∨ v 120 ∨ v 228 ∨ v 156 ∨ v 75 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 33 ∨ ¬ v 34 ∨ v 2 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b110 : ¬ v 110 := u1x0 (d21369 v h) 
  have b78 : ¬ v 78 := u1x0 (d21368 v h) 
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b118 : ¬ v 118 := u2x0 (d7939 v h) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u4x2 (d17357 v h) b106 b107 b27
  have b76 : ¬ v 76 := u9x4 (d19970 v h) b107 b124 b196 b266 b19 b27 b110 b106
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b42 : ¬ v 42 := u6x0 (d21012 v h) (neg2 b36) (neg2 b34) b78 b80 b77
  have b10 : v 10 := u5x1 h.g11.c1174 b6 (neg2 b70) b75 b76
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b43 : v 43 := u12x9 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b4 b190 b226 b6 (neg2 b70) b118
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d21434 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 27 ∨ ¬ v 79 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 3 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u1x0 (d21101 v h) 
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b41 : v 41 := u5x2 (d16370 v h) b11 b2 b3 b4
  have b194 : ¬ v 194 := u5x0 (d16369 v h) b305 b4 b11 b2
  have b230 : ¬ v 230 := u5x0 (d16371 v h) b305 b2 b4 b11
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d21435 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 14 ∨ ¬ v 4 ∨ v 39 ∨ v 33 ∨ ¬ v 34 ∨ v 66 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b10 : v 10 := u5x1 h.g10.c1099 b3 (neg2 b70) b14 b68
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

end Cached8101.EightSquare
