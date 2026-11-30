import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup18

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d13668 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 59 ∨ ¬ v 5 ∨ v 230 ∨ ¬ v 34 ∨ ¬ v 194 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b308 : v 308 := u7x1 (d13176 v h) (neg2 b5) b46 b230 (neg2 b6) (neg2 b11) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6525 (neg2 b248) b30
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d13669 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 194 ∨ v 63 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : ¬ v 230 := u5x0 (d13651 v h) (neg2 b194) b58 b61 b2
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b41 : ¬ v 41 := u9x0 (d13668 v h) b59 (neg2 b5) b230 (neg2 b34) (neg2 b194) (neg2 b11) (neg2 b4) (neg2 b1)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b12 : v 12 := u13x1 (d13667 v h) b41 (neg2 b18) (neg2 b76) b59 (neg2 b5) b230 (neg2 b34) b15 b3 (neg2 b11) (neg2 b4) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b6 : ¬ v 6 := u4x2 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b12)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  exact u5x5 h.g42.c5593 b22 b127 b163 b54 b62

theorem d13670 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 96 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2898 b58 b61 b62 b63
  have b194 : v 194 := u8x0 (d13666 v h) b63 b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b230 : ¬ v 230 := u5x0 (d13651 v h) (neg2 b194) b58 b61 b2
  have b5 : ¬ v 5 := u10x0 (d13669 v h) (neg2 b194) b63 b3 (neg2 b11) (neg2 b4) b58 (neg2 b57) b61 (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b41 : v 41 := u8x3 (d10738 v h) (neg2 b6) (neg2 b4) b5 (neg2 b34) b153 b3 (neg2 b199)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b48 : ¬ v 48 := u4x1 h.g8.c735 (neg2 b41) (neg2 b57) (neg2 b64)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u6x2 (d11236 v h) (neg2 b1) (neg2 b59) (neg2 b57) b35 b153
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b220 : ¬ v 220 := u5x3 h.g44.c6175 b16 b122 b48 b230
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b363 : ¬ v 363 := u2x0 h.g54.c7274 b220
  exact u5x5 h.g54.c7290 (neg2 b72) b361 b362 b363 b364

theorem d13671 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ ¬ v 14 ∨ ¬ v 63 ∨ v 153 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b59 : ¬ v 59 := u4x2 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b63)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d13672 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 96 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b63 : v 63 := u7x0 (d13670 v h) b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4434 b2 (neg2 b158) (neg2 b194) b58
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b230 : ¬ v 230 := u5x0 (d13651 v h) (neg2 b194) b58 b61 b2
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b5 : v 5 := u9x0 (d13671 v h) (neg2 b34) (neg2 b14) (neg2 b63) b153 (neg2 b4) b58 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b41 : ¬ v 41 := u9x0 (d13668 v h) b59 (neg2 b5) b230 (neg2 b34) (neg2 b194) (neg2 b11) (neg2 b4) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b189 : ¬ v 189 := u4x3 (d7987 v h) b230 b3 b41
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d13673 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 194 ∨ v 354 ∨ v 96 ∨ v 3 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b12 : v 12 := u6x3 (d13390 v h) b230 b194 b3 (neg2 b11) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : ¬ v 9 := u7x0 (d13663 v h) (neg2 b41) (neg2 b12) b194 (neg2 b11) b61 (neg2 b1)
  exact u2x2 (d8050 v h) (neg2 b136) b9

theorem d13674 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b63 : v 63 := u7x0 (d13670 v h) b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b194 : ¬ v 194 := u7x0 (d13672 v h) b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u9x0 (d13673 v h) b194 b354 b96 b3 (neg2 b11) b58 b61 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x0 h.g4.c353 (neg2 b14) (neg2 b59) (neg2 b63)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b64 : ¬ v 64 := u9x2 (d13664 v h) b5 b194 b96 (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  exact u5x5 h.g21.c2892 b58 b61 b62 b71 b64

theorem d13675 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 39 ∨ v 38 ∨ ¬ v 33 ∨ ¬ v 14 ∨ ¬ v 63 ∨ ¬ v 71 ∨ ¬ v 96 ∨ v 153 ∨ v 69 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b34 : ¬ v 34 := u9x1 (d13671 v h) b5 (neg2 b14) (neg2 b63) b153 (neg2 b4) b58 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b40 : v 40 := u5x4 h.g15.c1869 b34 b69 b38 b39
  have b59 : ¬ v 59 := u4x2 h.g4.c353 (neg2 b6) (neg2 b14) (neg2 b63)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  exact u2x2 h.g55.c7432 (neg2 b382) b148

theorem d13676 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b3 : ¬ v 3 := u6x0 (d13659 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b96 : v 96 := u6x0 (d13674 v h) (neg2 b11) b58 b61 (neg2 b72) (neg2 b1)
  have b71 : v 71 := u5x3 h.g21.c2891 b58 b61 b62 (neg2 b96)
  have b63 : v 63 := u5x3 h.g21.c2897 b58 b61 b62 (neg2 b96)
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b5 : v 5 := u14x0 (d13675 v h) b39 b38 (neg2 b33) (neg2 b14) (neg2 b63) (neg2 b71) (neg2 b96) b153 b69 (neg2 b4) b58 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b35 : ¬ v 35 := u3x1 (d12655 v h) (neg2 b113) (neg2 b5)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b40 : v 40 := u5x4 h.g16.c1977 b35 (neg2 b81) b38 b39
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13677 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 13 ∨ ¬ v 63 ∨ v 364 ∨ v 225 ∨ ¬ v 15 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 57 ∨ ¬ v 72 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b105 : ¬ v 105 := u3x1 (d12991 v h) (neg2 b113) (neg2 b5)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b6 : v 6 := u4x0 (d11618 v h) (neg2 b71) (neg2 b70) b105
  have b39 : ¬ v 39 := u4x1 h.g8.c678 (neg2 b33) (neg2 b57) (neg2 b63)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b189 : v 189 := u5x3 h.g42.c5802 b13 b39 b153 b225
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  exact u5x5 h.g54.c7290 (neg2 b72) b361 b362 b363 b364

theorem d13678 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 382 ∨ ¬ v 5 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b136 : ¬ v 136 := u3x1 h.g56.c7437 (neg2 b382) b61
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b354 : ¬ v 354 := u3x0 h.g53.c7207 (neg2 b148) b64
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b71 : ¬ v 71 := u11x0 (d13677 v h) b13 (neg2 b63) b364 b225 (neg2 b15) (neg2 b5) b3 (neg2 b57) (neg2 b72) b2
  have b62 : v 62 := u5x2 h.g21.c2892 b58 b61 b71 b64
  have b12 : ¬ v 12 := u4x0 h.g4.c362 (neg2 b14) (neg2 b62) (neg2 b63)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b247 : ¬ v 247 := u3x0 h.g32.c4064 (neg2 b72) b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b39 : ¬ v 39 := u4x1 h.g8.c698 (neg2 b38) (neg2 b62) (neg2 b63)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d13679 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 144 ∨ ¬ v 74 ∨ v 215 ∨ v 179 ∨ v 249 ∨ v 273 ∨ v 265 ∨ v 3 ∨ v 11 ∨ ¬ v 4 ∨ v 250 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b178 : ¬ v 178 := u3x0 h.g27.c3618 (neg2 b74) b23
  have b214 : ¬ v 214 := u3x0 h.g30.c3850 (neg2 b74) b23
  have b251 : v 251 := u6x4 (d11585 v h) (neg2 b74) b13 b215 b179 b23
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b312 : ¬ v 312 := u3x0 h.g49.c6857 (neg2 b252) b23
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b266 : ¬ v 266 := u3x0 h.g45.c6476 (neg2 b176) b22
  have b175 : v 175 := u4x3 h.g27.c3606 (neg2 b176) b173 b174
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b88 : v 88 := u2x1 h.g27.c3598 (neg2 b175)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b47 : v 47 := u3x2 h.g33.c4093 (neg2 b251) (neg2 b88)
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b18) (neg2 b21)
  have b42 : ¬ v 42 := u4x2 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b47)
  have b46 : ¬ v 46 := u4x2 h.g3.c306 (neg2 b12) (neg2 b14) (neg2 b47)
  have b71 : ¬ v 71 := u5x3 h.g10.c1088 b3 b10 b66 (neg2 b72)
  exact u6x6 (d13329 v h) b3 b10 b42 b46 b71 b2

theorem d13680 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 13 ∨ v 364 ∨ ¬ v 15 ∨ ¬ v 5 ∨ v 361 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b16 : ¬ v 16 := u4x3 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b362 : v 362 := u5x2 h.g54.c7290 (neg2 b72) b361 b363 b364
  exact u2x2 h.g54.c7266 (neg2 b362) b184

theorem d13681 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 5 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b136 : ¬ v 136 := u3x1 h.g56.c7437 (neg2 b382) b61
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b354 : ¬ v 354 := u3x0 h.g53.c7207 (neg2 b148) b64
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b63 : ¬ v 63 := u8x0 (d13678 v h) (neg2 b382) (neg2 b5) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b179 : ¬ v 179 := u3x0 h.g27.c3630 (neg2 b96) b63
  have b215 : ¬ v 215 := u3x0 h.g30.c3862 (neg2 b96) b63
  have b74 : v 74 := u5x2 h.g21.c2960 b59 b61 b63 (neg2 b96)
  have b144 : ¬ v 144 := u3x1 h.g56.c7439 (neg2 b382) b63
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b13 : v 13 := u14x0 (d13679 v h) b144 (neg2 b74) b215 b179 b249 b273 b265 b3 b11 (neg2 b4) b250 (neg2 b72) (neg2 b1)
  have b14 : ¬ v 14 := u8x0 (d13680 v h) (neg2 b13) b364 (neg2 b15) (neg2 b5) b361 (neg2 b72) (neg2 b1)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b47 : v 47 := u5x2 h.g43.c5852 b14 b122 (neg2 b216) b63
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b6 : ¬ v 6 := u4x1 h.g2.c204 (neg2 b4) (neg2 b18) (neg2 b19)
  exact u5x5 h.g37.c4714 b6 b122 b43 (neg2 b199) b59

theorem d13682 (v : Nat → Prop) (h : Inputs v) : v 144 ∨ v 252 ∨ v 215 ∨ v 180 ∨ v 214 ∨ v 63 ∨ v 96 ∨ v 356 ∨ v 355 ∨ v 94 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : ¬ v 144 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  exact u3x3 h.g30.c3846 (neg2 b213) (neg2 b93) b63

theorem d13683 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 14 ∨ v 63 ∨ v 96 ∨ v 59 ∨ ¬ v 5 ∨ v 3 ∨ v 11 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b144 : v 144 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1091 b3 b66 b14 (neg2 b72)
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b298 : ¬ v 298 := u3x0 h.g48.c6742 (neg2 b144) b63
  have b141 : v 141 := u4x1 h.g25.c3399 (neg2 b144) b142 b143
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b81 : v 81 := u2x1 h.g24.c3375 (neg2 b141)
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b156 : ¬ v 156 := u5x3 (d13143 v h) b58 b93 b96 b101
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b198 : v 198 := u6x1 (d13605 v h) (neg2 b95) b195 b105 b59 (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b6 : v 6 := u3x2 h.g29.c3749 (neg2 b198) (neg2 b72)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b41 : v 41 := u9x0 (d13473 v h) (neg2 b106) b3 b9 (neg2 b6) (neg2 b10) b58 b11 (neg2 b1)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d13684 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 63 ∨ v 96 ∨ v 59 ∨ ¬ v 5 ∨ v 3 ∨ v 11 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1091 b3 b66 b14 (neg2 b72)
  have b144 : ¬ v 144 := u11x0 (d13683 v h) b14 b63 b96 b59 (neg2 b5) b3 b11 b58 (neg2 b72) (neg2 b1)
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  have b195 : ¬ v 195 := u3x0 h.g28.c3730 (neg2 b93) b59
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b73 : v 73 := u5x1 h.g10.c1127 b6 (neg2 b70) b14 (neg2 b72)
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  exact u4x4 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17) (neg2 b19)

theorem d13685 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 41 ∨ v 198 ∨ v 196 ∨ v 106 ∨ v 96 ∨ v 59 ∨ ¬ v 5 ∨ v 3 ∨ v 94 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  have b195 : ¬ v 195 := u3x0 h.g28.c3730 (neg2 b93) b59
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  exact u2x2 h.g28.c3739 (neg2 b197) b91

theorem d13686 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 96 ∨ v 59 ∨ ¬ v 5 ∨ v 3 ∨ v 94 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b95 : v 95 := u11x0 (d13685 v h) b41 b198 b196 b106 b96 b59 (neg2 b5) b3 b94 (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : v 19 := u3x2 h.g28.c3726 (neg2 b195) (neg2 b73)
  exact u4x4 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17) (neg2 b19)

theorem d13687 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 96 ∨ ¬ v 5 ∨ v 3 ∨ v 11 ∨ v 58 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b6 : v 6 := u8x0 (d13686 v h) b96 b59 (neg2 b5) b3 b94 (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  exact u10x10 (d13684 v h) b14 b63 b96 b59 (neg2 b5) b3 b11 b58 (neg2 b72) (neg2 b1)

theorem d13688 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b96 : ¬ v 96 := u7x0 (d13681 v h) (neg2 b5) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b6 : v 6 := u8x0 (d13686 v h) b96 b59 (neg2 b5) b3 b94 (neg2 b72) (neg2 b1)
  have b13 : ¬ v 13 := u9x0 (d13687 v h) b96 (neg2 b5) b3 b11 b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b67 : v 67 := u5x3 h.g10.c1085 b3 b10 b66 (neg2 b72)
  have b331 : v 331 := u5x3 h.g51.c7025 (neg2 b67) b329 b330 b332
  have b41 : v 41 := u8x4 (d13500 v h) b96 b329 b249 (neg2 b67) b3 b94 b2
  have b194 : ¬ v 194 := u3x1 h.g51.c7011 (neg2 b331) b2
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6174 b16 b122 b48 b194 b64

theorem d13689 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 6 ∨ v 59 ∨ v 251 ∨ v 5 ∨ v 3 ∨ v 11 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b194 : ¬ v 194 := u5x3 h.g34.c4425 b2 b34 b153 b58
  have b50 : v 50 := u5x3 h.g34.c4428 b2 b34 b153 b58
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b39 : ¬ v 39 := u4x3 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b35)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b225 : v 225 := u5x4 h.g43.c5808 b13 b39 b153 b55
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b41 : v 41 := u6x3 (d10728 v h) (neg2 b225) (neg2 b6) (neg2 b4) b3 (neg2 b199)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b9 : v 9 := u9x2 (d13428 v h) b5 (neg2 b4) b153 b59 (neg2 b6) (neg2 b10) b58 (neg2 b1)
  have b16 : v 16 := u5x0 h.g44.c6174 b122 b48 b194 b64
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

theorem d13690 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 63 ∨ ¬ v 13 ∨ v 194 ∨ ¬ v 189 ∨ v 300 ∨ v 96 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b229 : ¬ v 229 := u2x0 h.g31.c3946 b96
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b93 : v 93 := u4x0 h.g20.c2736 b94 b95 b96
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b136 : v 136 := u2x1 h.g48.c6736 (neg2 b298)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b14 : v 14 := u5x0 h.g43.c5849 b122 b47 b194 b63
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5199 b10 b122 b45 b194 b61

theorem d13691 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 59 ∨ v 96 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b194 : ¬ v 194 := u5x3 h.g34.c4425 b2 b34 b153 b58
  have b13 : v 13 := u12x0 (d13689 v h) (neg2 b6) b59 b251 b5 b3 b11 (neg2 b4) b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b95 : v 95 := u11x0 (d13690 v h) b63 (neg2 b13) b194 (neg2 b189) b300 b96 b3 b58 b61 (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b354 : v 354 := u4x1 h.g53.c7224 (neg2 b95) b355 b356
  have b198 : v 198 := u6x1 (d13605 v h) (neg2 b95) b195 b105 b59 (neg2 b1)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b136 : ¬ v 136 := u3x1 h.g53.c7205 (neg2 b354) b61
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b76 : ¬ v 76 := u6x5 (d11634 v h) b19 b195 (neg2 b74) (neg2 b75) (neg2 b199)
  have b43 : v 43 := u3x2 h.g29.c3753 (neg2 b198) (neg2 b88)
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d13692 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 96 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b6 : ¬ v 6 := u8x0 (d13691 v h) b59 b96 b3 b58 b61 (neg2 b72) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b34 : ¬ v 34 := u6x2 (d13628 v h) b6 b5 b58 (neg2 b72) (neg2 b1)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b17 : ¬ v 17 := u9x3 (d12749 v h) (neg2 b199) b2 b68 (neg2 b35) b67 (neg2 b19) b59 b101
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d13693 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 59 ∨ v 5 ∨ v 58 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b34 : ¬ v 34 := u6x2 (d13628 v h) b6 b5 b58 (neg2 b72) (neg2 b1)
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b17 : ¬ v 17 := u4x0 h.g5.c478 (neg2 b19) (neg2 b57) (neg2 b59)
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d13698 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 250 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b250 : ¬ v 250 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c353 (neg2 b6) (neg2 b59) (neg2 b63)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  exact u6x6 (d13626 v h) b14 b13 b250 b249 (neg2 b72) (neg2 b70)

theorem d13699 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 96 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b96 : ¬ v 96 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b59 : v 59 := u7x0 (d13692 v h) b96 b3 b58 b61 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u7x0 (d13693 v h) (neg2 b59) b5 b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u7x0 (d13698 v h) (neg2 b6) (neg2 b59) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b251 : ¬ v 251 := u2x0 h.g32.c4087 b96
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b68 : ¬ v 68 := u4x2 (d7869 v h) b11 b13 b2
  have b15 : v 15 := u4x2 (d7870 v h) b11 b13 b2
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b62 : v 62 := u5x2 h.g21.c2898 b58 b61 b63 b64
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b12 : ¬ v 12 := u4x1 h.g4.c352 (neg2 b6) (neg2 b59) (neg2 b62)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b41 : v 41 := u9x0 (d13496 v h) b3 b67 (neg2 b4) b68 b5 (neg2 b6) (neg2 b10) (neg2 b1)
  have b71 : ¬ v 71 := u7x2 (d13383 v h) b12 (neg2 b72) b209 b137 b245 b261
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  exact u5x5 h.g18.c2329 b43 b45 b46 b47 b48

theorem d13700 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 15 ∨ v 71 ∨ v 68 ∨ ¬ v 62 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 5 ∨ v 3 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b41 : v 41 := u9x0 (d13496 v h) b3 b67 (neg2 b4) b68 b5 (neg2 b6) (neg2 b10) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g8.c733 (neg2 b41) (neg2 b57) (neg2 b62)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  have b45 : v 45 := u5x1 h.g18.c2329 b43 b46 b47 b48
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d13701 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 59 ∨ v 5 ∨ v 3 ∨ v 11 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b12 : ¬ v 12 := u4x1 h.g4.c352 (neg2 b6) (neg2 b59) (neg2 b62)
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b71 : ¬ v 71 := u7x2 (d13383 v h) b12 (neg2 b72) b209 b137 b245 b261
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b67 : v 67 := u14x0 (d13700 v h) (neg2 b15) b71 b68 (neg2 b62) (neg2 b13) (neg2 b6) (neg2 b59) b5 b3 (neg2 b4) (neg2 b57) (neg2 b72) (neg2 b1)
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u6x6 (d13553 v h) b12 b174 b246 b210 (neg2 b72) b11

theorem d13702 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : ¬ v 96 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u7x0 (d13692 v h) b96 b3 b58 b61 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u7x0 (d13693 v h) (neg2 b59) b5 b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u7x0 (d13698 v h) (neg2 b6) (neg2 b59) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b13 : v 13 := u7x0 (d13699 v h) b96 b3 b58 b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u11x0 (d13701 v h) (neg2 b13) (neg2 b6) (neg2 b59) b5 b3 b11 (neg2 b4) (neg2 b57) (neg2 b72) (neg2 b1)
  have b64 : v 64 := u5x4 h.g20.c2844 b58 b69 b62 b63
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b71 : v 71 := u4x0 (d7864 v h) b2 b15 b11
  exact u7x7 (d13093 v h) b16 b254 b253 b217 b148 (neg2 b71) b2

theorem d13705 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 14 ∨ v 13 ∨ v 63 ∨ v 153 ∨ ¬ v 4 ∨ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b39 : v 39 := u5x1 h.g42.c5804 b13 b153 b189 b63
  exact u4x4 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34) (neg2 b39)

theorem d13706 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b96 : v 96 := u6x0 (d13702 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b6 : v 6 := u7x0 (d13693 v h) (neg2 b59) b5 b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u7x0 (d13698 v h) (neg2 b6) (neg2 b59) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b62 : v 62 := u5x2 h.g21.c2897 b58 b61 b63 (neg2 b96)
  have b12 : ¬ v 12 := u4x1 h.g4.c352 (neg2 b6) (neg2 b59) (neg2 b62)
  have b13 : ¬ v 13 := u11x1 (d13701 v h) (neg2 b62) (neg2 b6) (neg2 b59) b5 b3 b11 (neg2 b4) (neg2 b57) (neg2 b72) (neg2 b1)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b68 : ¬ v 68 := u4x0 (d13560 v h) b12 b11 b2
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b14 : v 14 := u6x0 (d13626 v h) b13 b250 b249 (neg2 b72) (neg2 b70)
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b189 : v 189 := u8x0 (d13705 v h) (neg2 b14) b13 b63 b153 (neg2 b4) b58 b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b332 : ¬ v 332 := u3x0 h.g51.c7023 (neg2 b248) b11
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d13707 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ v 230 ∨ v 64 ∨ ¬ v 15 ∨ v 59 ∨ v 5 ∨ v 3 ∨ ¬ v 4 ∨ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b9 : v 9 := u9x2 (d13428 v h) b5 (neg2 b4) b153 b59 (neg2 b6) (neg2 b10) b58 (neg2 b1)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b194 : ¬ v 194 := u5x3 h.g34.c4425 b2 b34 b153 b58
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b48 : v 48 := u5x2 h.g44.c6174 b16 b122 b194 b64
  exact u4x4 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41) (neg2 b48)

theorem d13708 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u6x0 (d13688 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b96 : v 96 := u6x0 (d13702 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u6x0 (d13706 v h) b3 b58 b61 (neg2 b72) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b198 : ¬ v 198 := u3x0 h.g29.c3754 (neg2 b96) b59
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b136 : ¬ v 136 := u3x1 h.g56.c7437 (neg2 b382) b61
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b10 : v 10 := u3x2 h.g32.c4039 (neg2 b243) (neg2 b72)
  have b6 : ¬ v 6 := u11x0 (d13707 v h) (neg2 b10) b230 b64 (neg2 b15) b59 b5 b3 (neg2 b4) b58 (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b34 : ¬ v 34 := u6x2 (d13628 v h) b6 b5 b58 (neg2 b72) (neg2 b1)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b17 : ¬ v 17 := u9x3 (d12749 v h) (neg2 b199) b2 b68 (neg2 b35) b67 (neg2 b19) b59 b101
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d13709 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 59 ∨ v 5 ∨ v 11 ∨ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b34 : ¬ v 34 := u6x2 (d13628 v h) b6 b5 b58 (neg2 b72) (neg2 b1)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b17 : ¬ v 17 := u9x3 (d12749 v h) (neg2 b199) b2 b68 (neg2 b35) b67 (neg2 b19) b59 b101
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d13710 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 155 ∨ v 43 ∨ v 194 ∨ ¬ v 189 ∨ v 59 ∨ v 63 ∨ ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b16 : ¬ v 16 := u4x3 h.g0.c7 (neg2 b1) (neg2 b15) (neg2 b3)
  have b74 : v 74 := u5x2 h.g21.c2961 b59 b61 b63 b64
  have b48 : v 48 := u5x2 h.g44.c6174 b16 b122 b194 b64
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b41 : ¬ v 41 := u4x2 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b48)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b235 : ¬ v 235 := u6x4 (d10475 v h) (neg2 b189) b43 b41 b155 b2
  exact u4x4 (d8014 v h) b17 b235 b41 (neg2 b189)

theorem d13711 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 67 ∨ ¬ v 35 ∨ ¬ v 189 ∨ ¬ v 6 ∨ v 59 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b45 : v 45 := u5x2 h.g40.c5199 b10 b122 b194 b61
  have b43 : ¬ v 43 := u4x2 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b45)
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b15 : ¬ v 15 := u12x0 (d13710 v h) b155 b43 b194 (neg2 b189) b59 b63 (neg2 b3) (neg2 b4) (neg2 b57) b61 (neg2 b1)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b71 : v 71 := u4x0 (d7864 v h) b2 b15 b11
  have b8 : v 8 := u5x0 h.g12.c1259 b10 (neg2 b70) (neg2 b71) (neg2 b72)
  have b12 : v 12 := u7x0 (d13383 v h) (neg2 b72) (neg2 b71) b209 b137 b245 b261
  have b16 : v 16 := u7x0 (d13093 v h) b254 b253 b217 b148 (neg2 b71) b2
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b57)
  have b64 : ¬ v 64 := u4x3 h.g4.c343 (neg2 b3) (neg2 b16) (neg2 b57)
  exact u5x5 h.g22.c3060 b60 b61 b62 b63 b64

theorem d13712 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 189 ∨ v 5 ∨ ¬ v 3 ∨ v 11 ∨ ¬ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b22 : v 22 := u5x1 (d8301 v h) b11 b209 (neg2 b68) b5
  have b12 : v 12 := u4x1 (d13560 v h) (neg2 b68) b11 b2
  have b17 : ¬ v 17 := u4x2 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b22)
  have b18 : ¬ v 18 := u4x2 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b22)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d13713 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 189 ∨ v 59 ∨ v 5 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b68 : ¬ v 68 := u7x0 (d13712 v h) (neg2 b189) b5 (neg2 b3) b11 (neg2 b4) b2
  have b6 : v 6 := u7x0 (d13709 v h) b59 b5 b11 b58 (neg2 b72) (neg2 b1)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b173 : ¬ v 173 := u2x0 (d7949 v h) b11
  have b137 : ¬ v 137 := u2x0 (d7942 v h) b11
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b67 : v 67 := u10x1 (d13711 v h) b68 (neg2 b35) (neg2 b189) (neg2 b6) b59 b58 b61 (neg2 b72) (neg2 b1)
  have b76 : v 76 := u4x0 (d7892 v h) (neg2 b67) b11 b5
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b138 : ¬ v 138 := u3x0 h.g24.c3359 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  have b17 : v 17 := u5x0 (d11743 v h) (neg2 b75) b114 b113 (neg2 b76)
  have b12 : v 12 := u6x0 (d13553 v h) b174 b246 b210 (neg2 b72) b11
  have b22 : v 22 := u8x0 (d11785 v h) b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d13714 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 59 ∨ v 5 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u7x0 (d13709 v h) b59 b5 b11 b58 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u8x0 (d13713 v h) (neg2 b189) b59 b5 b58 b61 (neg2 b72) (neg2 b1)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b17 : v 17 := u3x1 (d12923 v h) (neg2 b189) (neg2 b153)
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b76 : v 76 := u5x4 h.g21.c2959 b59 b61 b74 b63
  exact u6x6 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)

theorem d13715 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 155 ∨ v 59 ∨ v 63 ∨ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  exact u5x5 h.g21.c2959 b59 b61 b74 b63 b76

theorem d13716 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 5 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u7x0 (d13709 v h) b59 b5 b11 b58 (neg2 b72) (neg2 b1)
  have b189 : ¬ v 189 := u7x0 (d13714 v h) b59 b5 b58 b61 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  have b43 : v 43 := u5x2 h.g36.c4687 b5 b35 (neg2 b199) b59
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b18 : v 18 := u6x0 (d13715 v h) b155 b59 b63 b61 (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b151 : ¬ v 151 := u3x0 h.g25.c3444 (neg2 b75) b17
  have b152 : v 152 := u5x4 h.g25.c3457 (neg2 b153) b149 b150 b151
  have b88 : v 88 := u2x1 h.g25.c3449 (neg2 b152)
  have b76 : ¬ v 76 := u3x1 h.g25.c3452 (neg2 b152) b17
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b74 : v 74 := u5x2 h.g21.c2959 b59 b61 b63 b76
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  exact u3x3 h.g23.c3204 (neg2 b114) (neg2 b74) b17

theorem d13717 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u6x0 (d13716 v h) b5 b58 b61 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  exact u7x7 (d13693 v h) b6 (neg2 b59) b5 b58 (neg2 b57) (neg2 b72) (neg2 b1)

theorem d13718 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b5 : v 5 := u5x0 (d13717 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b11 : ¬ v 11 := u5x0 (d13676 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b71 : ¬ v 71 := u5x3 h.g10.c1124 b6 b73 (neg2 b70) (neg2 b72)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b74 : v 74 := u5x2 h.g21.c2961 b59 b61 b63 b64
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  exact u3x3 (d12722 v h) b18 b101 (neg2 b74)

theorem d13719 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b4 : v 4 := u5x0 (d13647 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 (d13708 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b5 : v 5 := u5x0 (d13717 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b17 : v 17 := u5x0 (d13718 v h) b58 b61 (neg2 b72) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d13720 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 198 ∨ v 6 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u3x3 h.g22.c3149 (neg2 b107) (neg2 b91) b51

theorem d13721 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 194 ∨ v 230 ∨ ¬ v 43 ∨ v 71 ∨ ¬ v 3 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d10463 v h) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b64 : ¬ v 64 := u4x3 h.g2.c175 (neg2 b1) (neg2 b15) (neg2 b57)
  exact u7x7 (d13639 v h) (neg2 b3) b194 (neg2 b5) b64 (neg2 b15) b230 (neg2 b1)

theorem d13722 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 3 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b50 : ¬ v 50 := u7x0 (d13720 v h) b198 b6 (neg2 b18) (neg2 b58) (neg2 b57) (neg2 b1)
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b5 : ¬ v 5 := u8x0 (d13721 v h) b194 b230 (neg2 b43) b71 (neg2 b3) (neg2 b57) (neg2 b1)
  exact u2x2 (d7954 v h) (neg2 b195) b5

theorem d13723 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 208 ∨ v 172 ∨ v 241 ∨ v 247 ∨ v 243 ∨ ¬ v 45 ∨ v 230 ∨ v 194 ∨ ¬ v 3 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : ¬ v 172 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b136 : v 136 := u4x0 h.g39.c5097 b172 b208 b244
  have b11 : v 11 := u9x0 (d13645 v h) b276 b247 b230 b246 b4 b61 (neg2 b72) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d13724 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 230 ∨ v 194 ∨ ¬ v 43 ∨ ¬ v 3 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u6x0 (d13722 v h) (neg2 b3) b59 b61 (neg2 b72) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b19 : ¬ v 19 := u8x0 (d13527 v h) b67 (neg2 b18) (neg2 b6) b68 b5 (neg2 b58) (neg2 b1)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b45 : v 45 := u5x1 h.g17.c2144 b41 b66 (neg2 b87) b68
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b243 : ¬ v 243 := u2x0 h.g32.c4037 b96
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b162 : ¬ v 162 := u3x0 h.g26.c3521 (neg2 b92) b51
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b95 : v 95 := u13x0 (d13723 v h) b208 b172 b241 b247 b243 (neg2 b45) b230 b194 (neg2 b3) b61 (neg2 b72) (neg2 b1)
  have b62 : v 62 := u5x2 h.g21.c2974 b59 b61 (neg2 b95) b76
  have b22 : ¬ v 22 := u4x1 h.g5.c487 (neg2 b18) (neg2 b58) (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g9.c761 (neg2 b49) (neg2 b57) (neg2 b62)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d13725 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 41 ∨ v 5 ∨ ¬ v 3 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b21 : v 21 := u3x2 h.g24.c3336 (neg2 b134) (neg2 b75)
  have b95 : ¬ v 95 := u3x1 h.g24.c3340 (neg2 b134) b61
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b68 : v 68 := u5x4 h.g19.c2466 b49 b53 b66 b67
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  exact u3x3 h.g31.c3980 (neg2 b234) (neg2 b68) b5

theorem d13726 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 68 ∨ ¬ v 18 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 57 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b33 : ¬ v 33 := u4x0 h.g8.c673 (neg2 b34) (neg2 b57) (neg2 b58)
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d13727 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 3 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u6x0 (d13722 v h) (neg2 b3) b59 b61 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b50 : ¬ v 50 := u7x0 (d13725 v h) b41 b5 (neg2 b3) b61 (neg2 b72) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b34 : ¬ v 34 := u7x0 (d13726 v h) b68 (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x4 h.g35.c4436 b2 b34 (neg2 b158) b50
  exact u9x9 (d13724 v h) b50 b230 b194 (neg2 b43) (neg2 b3) b59 b61 (neg2 b72) (neg2 b1)

theorem d13728 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g4.c337 (neg2 b3) (neg2 b57) (neg2 b58)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b6 : v 6 := u6x0 (d13722 v h) (neg2 b3) b59 b61 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b43 : ¬ v 43 := u6x0 (d13727 v h) (neg2 b3) b59 b61 (neg2 b72) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4687 b5 b43 (neg2 b199) b59
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b76 : ¬ v 76 := u5x4 (d11505 v h) b17 (neg2 b75) b113 (neg2 b74)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b63 : ¬ v 63 := u6x0 (d13658 v h) (neg2 b3) b250 (neg2 b57) (neg2 b72) (neg2 b1)
  have b49 : v 49 := u3x2 h.g23.c3223 (neg2 b116) (neg2 b92)
  have b34 : ¬ v 34 := u7x0 (d13726 v h) b68 (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b50 : ¬ v 50 := u4x1 h.g9.c757 (neg2 b49) (neg2 b57) (neg2 b58)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b41 : ¬ v 41 := u4x0 h.g8.c733 (neg2 b46) (neg2 b57) (neg2 b62)
  exact u4x4 (d8512 v h) b41 b43 (neg2 b225) (neg2 b199)

theorem d13729 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ ¬ v 225 ∨ v 25 ∨ ¬ v 113 ∨ ¬ v 21 ∨ ¬ v 18 ∨ ¬ v 35 ∨ v 68 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 72 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b4 : ¬ v 4 := u7x2 (d13561 v h) b68 b3 b67 (neg2 b18) (neg2 b58) b66
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b26 : ¬ v 26 := u4x2 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b29)
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : v 110 := u8x3 (d11206 v h) (neg2 b113) b157 b155 b26 b43 (neg2 b158) (neg2 b33)
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d13730 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 25 ∨ v 34 ∨ ¬ v 113 ∨ ¬ v 21 ∨ ¬ v 18 ∨ ¬ v 35 ∨ v 5 ∨ v 68 ∨ v 3 ∨ ¬ v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : v 113 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b67 : v 67 := u12x0 (d13729 v h) (neg2 b225) b25 (neg2 b113) (neg2 b21) (neg2 b18) (neg2 b35) b68 b3 (neg2 b58) (neg2 b72) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b198 : v 198 := u5x3 (d13177 v h) b5 b196 (neg2 b67) (neg2 b199)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d13731 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 35 ∨ v 5 ∨ v 68 ∨ v 3 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b25 : ¬ v 25 := u4x3 (d11564 v h) (neg2 b57) b73 (neg2 b33)
  have b50 : v 50 := u13x0 (d13730 v h) b25 b34 (neg2 b113) (neg2 b21) (neg2 b18) (neg2 b35) b5 b68 b3 (neg2 b58) (neg2 b72) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b67 : v 67 := u5x3 h.g19.c2466 b49 b53 b66 b68
  have b55 : v 55 := u5x3 h.g19.c2472 b49 b53 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b18) (neg2 b21)
  have b14 : ¬ v 14 := u4x1 h.g3.c320 (neg2 b4) (neg2 b50) (neg2 b55)
  exact u5x5 h.g10.c1091 b3 b10 b66 b14 (neg2 b72)

theorem d13732 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 10 ∨ v 67 ∨ ¬ v 4 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 57 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13733 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 68 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u8x0 (d13731 v h) (neg2 b35) b5 b68 b3 b61 (neg2 b72) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b50 : ¬ v 50 := u8x0 (d13732 v h) (neg2 b10) b67 (neg2 b4) b68 (neg2 b58) (neg2 b57) b66
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b63 : v 63 := u5x3 h.g21.c2960 b59 b61 b74 (neg2 b96)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d13734 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 4 ∨ ¬ v 10 ∨ v 67 ∨ ¬ v 5 ∨ v 68 ∨ v 3 ∨ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b6 : ¬ v 6 := u7x4 (d8760 v h) b68 b66 b67 b3 b33 (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d13735 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 290 ∨ v 35 ∨ v 18 ∨ v 50 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b235 : v 235 := u5x4 h.g35.c4516 b18 b34 (neg2 b158) b50
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  exact u3x3 h.g47.c6680 (neg2 b291) (neg2 b235) b35

theorem d13736 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ v 67 ∨ v 50 ∨ ¬ v 5 ∨ v 68 ∨ v 116 ∨ v 3 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b18 : ¬ v 18 := u7x4 (d13561 v h) b68 b3 (neg2 b4) b67 (neg2 b58) b66
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b35 : ¬ v 35 := u9x0 (d13734 v h) (neg2 b4) (neg2 b10) b67 (neg2 b5) b68 b3 b59 (neg2 b1)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b81 : ¬ v 81 := u8x0 (d13735 v h) b290 b35 b18 b50 (neg2 b58) (neg2 b57) (neg2 b158)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  exact u5x5 h.g35.c4516 b18 b34 (neg2 b158) b50 b235

theorem d13737 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 50 ∨ v 68 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b5 : v 5 := u6x0 (d13733 v h) b68 b59 b61 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b4 : ¬ v 4 := u12x0 (d13736 v h) (neg2 b10) b67 b50 (neg2 b5) b68 b116 b3 b59 (neg2 b58) (neg2 b57) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b34 : ¬ v 34 := u7x0 (d13726 v h) b68 (neg2 b18) b67 (neg2 b58) (neg2 b57) b66
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b49 : v 49 := u4x2 (d10029 v h) b50 (neg2 b225) b2
  have b41 : v 41 := u5x2 h.g33.c4141 b3 b122 b194 (neg2 b225)
  have b35 : ¬ v 35 := u3x1 (d12655 v h) (neg2 b113) (neg2 b5)
  have b198 : v 198 := u4x3 (d12396 v h) (neg2 b113) b197 b196
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : v 6 := u3x2 h.g29.c3749 (neg2 b198) (neg2 b72)
  have b27 : v 27 := u5x0 h.g38.c4852 b35 b43 b51 b59
  have b11 : ¬ v 11 := u6x2 (d13620 v h) (neg2 b6) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  exact u8x8 (d13480 v h) (neg2 b27) b4 b155 (neg2 b5) (neg2 b6) (neg2 b10) b11 (neg2 b1)

theorem d13738 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 4 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d13739 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 18 ∨ ¬ v 10 ∨ ¬ v 4 ∨ v 50 ∨ ¬ v 5 ∨ v 116 ∨ v 114 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b81 : ¬ v 81 := u8x0 (d13735 v h) b290 b35 b18 b50 (neg2 b58) (neg2 b57) (neg2 b158)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b37 : v 37 := u5x1 h.g16.c1981 b35 b74 (neg2 b83) b76
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  exact u5x5 h.g35.c4516 b18 b34 (neg2 b158) b50 b235

theorem d13740 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 4 ∨ v 50 ∨ ¬ v 5 ∨ v 68 ∨ v 116 ∨ v 3 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b18 : ¬ v 18 := u7x0 (d13738 v h) (neg2 b10) (neg2 b4) b68 (neg2 b58) (neg2 b57) (neg2 b1)
  have b35 : v 35 := u12x0 (d13739 v h) b18 (neg2 b10) (neg2 b4) b50 (neg2 b5) b116 b114 b59 (neg2 b58) (neg2 b57) (neg2 b1)
  have b113 : ¬ v 113 := u3x0 (d12655 v h) (neg2 b35) (neg2 b5)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b37 : v 37 := u5x1 h.g15.c1819 b33 b66 (neg2 b83) b68
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d13741 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 4 ∨ ¬ v 67 ∨ v 218 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b15 : ¬ v 15 := u4x1 h.g2.c175 (neg2 b1) (neg2 b57) (neg2 b64)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  exact u5x5 (d11798 v h) (neg2 b67) b182 b254 b218 b15

theorem d13742 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 68 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u6x0 (d13733 v h) b68 b59 b61 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b218 : ¬ v 218 := u2x0 h.g30.c3872 b90
  have b67 : v 67 := u7x0 (d13737 v h) b50 b68 b59 b61 (neg2 b72) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b4 : v 4 := u4x0 (d13114 v h) (neg2 b72) b156 b2
  have b10 : ¬ v 10 := u11x0 (d13740 v h) (neg2 b4) b50 (neg2 b5) b68 b116 b3 b59 (neg2 b58) (neg2 b57) (neg2 b1)
  have b14 : v 14 := u5x3 h.g10.c1091 b3 b10 b66 (neg2 b72)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b64 : ¬ v 64 := u7x0 (d13741 v h) (neg2 b4) (neg2 b67) b218 (neg2 b58) (neg2 b57) (neg2 b1)
  have b62 : v 62 := u5x2 h.g21.c2979 b59 b61 b63 b64
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u6x6 (d13553 v h) b12 b174 b246 b210 (neg2 b72) b11

theorem d13743 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 67 ∨ ¬ v 4 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b246 : ¬ v 246 := u3x0 h.g32.c4055 (neg2 b67) b11
  have b174 : ¬ v 174 := u3x0 h.g27.c3591 (neg2 b67) b11
  have b210 : ¬ v 210 := u3x0 h.g29.c3823 (neg2 b67) b11
  exact u6x6 (d13553 v h) b12 b174 b246 b210 (neg2 b72) b11

theorem d13744 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 67 ∨ ¬ v 4 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b16 : ¬ v 16 := u4x1 h.g4.c349 (neg2 b4) (neg2 b58) (neg2 b64)
  have b218 : v 218 := u7x3 (d13741 v h) (neg2 b64) (neg2 b4) (neg2 b67) (neg2 b58) (neg2 b57) (neg2 b1)
  exact u3x3 h.g30.c3874 (neg2 b218) (neg2 b70) b16

theorem d13745 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 4 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b14 : ¬ v 14 := u4x1 h.g4.c348 (neg2 b4) (neg2 b58) (neg2 b63)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u6x6 (d13626 v h) b14 b13 b250 b249 (neg2 b72) (neg2 b70)

theorem d13746 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 4 ∨ ¬ v 50 ∨ v 68 ∨ v 3 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  have b67 : ¬ v 67 := u6x1 (d13743 v h) (neg2 b62) (neg2 b4) b61 (neg2 b72) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1103 b3 b12 b67 (neg2 b72)
  exact u8x8 (d13732 v h) (neg2 b50) (neg2 b10) b67 (neg2 b4) b68 (neg2 b58) (neg2 b57) b66

theorem d13747 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 68 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u6x0 (d13742 v h) b68 b59 b61 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b63 : ¬ v 63 := u5x0 (d13745 v h) (neg2 b4) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u8x0 (d13746 v h) (neg2 b4) (neg2 b50) b68 b3 b61 (neg2 b72) (neg2 b1)
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b67 : ¬ v 67 := u6x1 (d13744 v h) (neg2 b64) (neg2 b4) (neg2 b58) (neg2 b57) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  exact u8x8 (d13732 v h) (neg2 b50) (neg2 b10) b67 (neg2 b4) b68 (neg2 b58) (neg2 b57) b66

theorem d13748 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b50 : v 50 := u6x0 (d13742 v h) b68 b59 b61 (neg2 b72) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 h.g9.c757 (neg2 b50) (neg2 b57) (neg2 b58)
  have b4 : ¬ v 4 := u6x0 (d13747 v h) b68 b59 b61 (neg2 b72) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b21 : ¬ v 21 := u4x1 h.g5.c458 (neg2 b18) (neg2 b50) (neg2 b53)
  exact u5x5 h.g12.c1331 b17 b21 b66 (neg2 b75) b68

theorem d13749 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u5x0 (d13748 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x1 h.g8.c673 (neg2 b33) (neg2 b57) (neg2 b58)
  have b38 : ¬ v 38 := u4x3 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b33)
  have b40 : v 40 := u5x4 h.g16.c1890 b34 (neg2 b81) b38 b71
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b63 : v 63 := u5x3 h.g21.c2979 b59 b61 b62 b64
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b74 : ¬ v 74 := u4x3 (d13174 v h) (neg2 b68) b23 b13
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u4x2 (d7878 v h) b74 b13 (neg2 b68)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b6 : ¬ v 6 := u6x0 (d13620 v h) (neg2 b5) (neg2 b11) b4 (neg2 b72) (neg2 b1)
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d13750 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 4 ∨ ¬ v 68 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g2.c173 (neg2 b1) (neg2 b57) (neg2 b62)
  have b12 : ¬ v 12 := u4x1 h.g4.c347 (neg2 b4) (neg2 b58) (neg2 b62)
  exact u4x4 (d13560 v h) (neg2 b68) b12 b11 b2

theorem d13751 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 10 ∨ ¬ v 76 ∨ ¬ v 4 ∨ ¬ v 58 ∨ ¬ v 57 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  exact u5x5 h.g12.c1332 b17 b21 b66 (neg2 b75) (neg2 b76)

theorem d13752 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b3 : ¬ v 3 := u5x0 (d13728 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b68 : v 68 := u5x0 (d13748 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b4 : v 4 := u5x0 (d13749 v h) b59 b61 (neg2 b72) (neg2 b1)
  have b63 : ¬ v 63 := u5x0 (d13745 v h) (neg2 b4) b61 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u6x0 (d13750 v h) (neg2 b4) (neg2 b68) (neg2 b58) (neg2 b57) (neg2 b1)
  have b76 : v 76 := u5x4 h.g21.c2977 b59 b61 b62 b63
  have b64 : v 64 := u5x4 h.g21.c2979 b59 b61 b62 b63
  have b67 : ¬ v 67 := u6x1 (d13744 v h) (neg2 b64) (neg2 b4) (neg2 b58) (neg2 b57) (neg2 b1)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b18 : ¬ v 18 := u7x0 (d13751 v h) (neg2 b10) (neg2 b76) (neg2 b4) (neg2 b58) (neg2 b57) (neg2 b1)
  have b155 : v 155 := u6x1 (d13715 v h) b18 b59 b63 b61 (neg2 b1)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b41 : ¬ v 41 := u4x0 h.g8.c729 (neg2 b42) (neg2 b57) (neg2 b58)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g8.c741 (neg2 b42) (neg2 b58) (neg2 b64)
  exact u5x5 h.g17.c2143 b41 b45 b66 b67 b48

theorem d13753 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u4x0 (d13752 v h) b61 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b49 : ¬ v 49 := u4x0 h.g9.c758 (neg2 b51) (neg2 b57) (neg2 b59)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b34 : ¬ v 34 := u4x0 h.g8.c680 (neg2 b35) (neg2 b58) (neg2 b59)
  exact u5x5 h.g35.c4435 b2 b34 (neg2 b158) b50 b225

theorem d13754 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u4x0 (d13632 v h) b61 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u4x0 (d13719 v h) b61 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u4x0 (d13752 v h) b61 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b6 : v 6 := u4x0 (d13753 v h) b61 (neg2 b72) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b35 : ¬ v 35 := u4x1 h.g8.c674 (neg2 b33) (neg2 b57) (neg2 b59)
  have b225 : v 225 := u6x2 (d11236 v h) (neg2 b1) (neg2 b59) (neg2 b57) b35 b153
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b220 : v 220 := u2x1 h.g54.c7274 (neg2 b363)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b163 : ¬ v 163 := u3x1 h.g51.c7070 (neg2 b338) b19
  have b16 : v 16 := u3x2 h.g48.c6817 (neg2 b307) (neg2 b220)
  have b24 : v 24 := u5x0 h.g44.c6238 b127 b163 (neg2 b220) b235
  have b12 : v 12 := u3x2 h.g54.c7280 (neg2 b363) (neg2 b212)
  have b22 : v 22 := u5x0 h.g42.c5588 b127 b163 (neg2 b212) b235
  exact u4x4 h.g2.c223 (neg2 b12) (neg2 b16) (neg2 b22) (neg2 b24)

theorem d13755 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 171 ∨ v 243 ∨ v 21 ∨ ¬ v 58 ∨ v 273 ∨ ¬ v 57 ∨ ¬ v 156 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b171 : ¬ v 171 := fun z => rejected (Or.inr (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b74 : ¬ v 74 := u8x0 (d12963 v h) b275 b243 b171 b170 b242 b21 b273
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b43 : v 43 := u5x0 h.g18.c2252 b73 b74 (neg2 b87) b76
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b41 : v 41 := u8x1 (d13153 v h) (neg2 b58) (neg2 b43) b3 b5 (neg2 b59) (neg2 b6) b2
  exact u4x4 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b57) (neg2 b59)

theorem d13756 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 57 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b17 : ¬ v 17 := u4x0 h.g5.c477 (neg2 b18) (neg2 b57) (neg2 b58)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b243 : ¬ v 243 := u3x0 h.g32.c4038 (neg2 b68) b9
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b64 : ¬ v 64 := u4x3 h.g5.c489 (neg2 b18) (neg2 b24) (neg2 b58)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b59 : ¬ v 59 := u9x0 (d13755 v h) b171 b243 b21 (neg2 b58) b273 (neg2 b57) (neg2 b156) (neg2 b1)
  have b63 : v 63 := u5x3 h.g21.c2925 b59 b73 b62 b64
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b23 : ¬ v 23 := u4x1 h.g5.c488 (neg2 b18) (neg2 b58) (neg2 b63)
  have b74 : ¬ v 74 := u4x3 (d13174 v h) (neg2 b68) b23 b13
  have b5 : v 5 := u4x2 (d7878 v h) b74 b13 (neg2 b68)
  have b43 : v 43 := u5x0 h.g18.c2252 b73 b74 (neg2 b87) b76
  have b6 : ¬ v 6 := u6x0 (d13620 v h) (neg2 b5) (neg2 b11) b4 (neg2 b72) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b42 : ¬ v 42 := u8x0 (d13315 v h) b17 b155 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2
  have b3 : ¬ v 3 := u4x0 h.g4.c342 (neg2 b14) (neg2 b57) (neg2 b63)
  exact u7x7 (d13271 v h) b3 b9 b42 b41 (neg2 b58) (neg2 b61) b2

theorem d13757 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 57 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u5x0 (d13756 v h) (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b364 : ¬ v 364 := u2x0 h.g54.c7282 b256
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b361 : v 361 := u5x1 h.g54.c7290 (neg2 b72) b362 b363 b364
  have b3 : v 3 := u2x1 (d8082 v h) (neg2 b361)
  have b10 : ¬ v 10 := u4x1 h.g4.c340 (neg2 b3) (neg2 b57) (neg2 b61)
  have b194 : v 194 := u8x1 (d13721 v h) (neg2 b5) b230 (neg2 b43) b71 (neg2 b3) (neg2 b57) (neg2 b1)
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u2x2 h.g46.c6553 (neg2 b276) b244

theorem d13758 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 59 ∨ ¬ v 57 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u5x0 (d13756 v h) (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b6 : v 6 := u7x0 (d13757 v h) (neg2 b5) b59 (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u6x2 (d13620 v h) (neg2 b6) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  exact u8x8 (d13641 v h) b273 (neg2 b10) b3 (neg2 b15) b11 b4 (neg2 b57) (neg2 b1)

theorem d13759 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 57 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b58 : ¬ v 58 := u5x0 (d13756 v h) (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b96 : v 96 := u5x2 (d13143 v h) b58 b93 (neg2 b156) b101
  have b382 : v 382 := u4x1 h.g56.c7456 (neg2 b96) b383 b384
  have b148 : v 148 := u2x1 h.g55.c7432 (neg2 b382)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b5 : ¬ v 5 := u6x0 (d13758 v h) b59 (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b10 : v 10 := u3x2 h.g32.c4039 (neg2 b243) (neg2 b72)
  have b3 : ¬ v 3 := u4x0 h.g4.c340 (neg2 b10) (neg2 b57) (neg2 b61)
  have b11 : v 11 := u8x4 (d13641 v h) b273 (neg2 b10) b3 (neg2 b15) b4 (neg2 b57) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  exact u7x7 (d13369 v h) (neg2 b57) b69 (neg2 b15) b71 b58 (neg2 b11) (neg2 b1)

theorem d13760 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : ¬ v 58 := u5x0 (d13756 v h) (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b59 : v 59 := u5x0 (d13759 v h) (neg2 b57) b4 (neg2 b72) (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g2.c170 (neg2 b1) (neg2 b57) (neg2 b59)
  have b6 : v 6 := u7x0 (d13693 v h) (neg2 b59) b5 b58 (neg2 b57) (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  exact u5x5 h.g10.c1085 b3 b10 b66 b67 (neg2 b72)

theorem d13761 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 5 ∨ ¬ v 59 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b53 : ¬ v 53 := u4x1 h.g9.c771 (neg2 b51) (neg2 b59) (neg2 b61)
  have b21 : ¬ v 21 := u4x1 h.g5.c491 (neg2 b19) (neg2 b59) (neg2 b61)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d13762 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 59 ∨ ¬ v 18 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  exact u5x5 h.g35.c4437 b2 b34 (neg2 b158) b50 b58

theorem d13763 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 5 ∨ ¬ v 59 ∨ v 57 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d13764 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 243 ∨ ¬ v 6 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 59 ∨ v 57 ∨ v 229 ∨ ¬ v 156 ∨ v 227 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b19 : ¬ v 19 := u6x0 (d13763 v h) b5 (neg2 b59) b57 (neg2 b18) b2
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b43 : ¬ v 43 := u7x1 (d13370 v h) b57 (neg2 b6) b230 b58 (neg2 b61) (neg2 b1)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b41 : ¬ v 41 := u6x3 (d10298 v h) (neg2 b9) b230 b194 (neg2 b3) (neg2 b1)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  exact u9x9 (d13404 v h) b67 b41 (neg2 b59) (neg2 b3) (neg2 b6) b5 b68 (neg2 b61) (neg2 b1)

theorem d13765 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 59 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b3 : v 3 := u6x0 (d13761 v h) b5 (neg2 b59) b4 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u6x0 (d13762 v h) b5 (neg2 b59) (neg2 b18) (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b58 : v 58 := u12x0 (d13764 v h) b243 (neg2 b6) (neg2 b3) b5 (neg2 b59) b57 b229 (neg2 b156) b227 (neg2 b61) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13766 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 206 ∨ v 242 ∨ v 136 ∨ ¬ v 72 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d13767 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u5x0 (d13765 v h) (neg2 b59) b4 (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c183 (neg2 b5) (neg2 b59) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b19 : ¬ v 19 := u4x1 h.g5.c484 (neg2 b18) (neg2 b58) (neg2 b59)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b10 : v 10 := u6x0 (d13766 v h) b206 b242 b136 (neg2 b72) b2
  have b6 : ¬ v 6 := u4x0 h.g4.c351 (neg2 b10) (neg2 b59) (neg2 b61)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b73 : ¬ v 73 := u3x1 h.g28.c3726 (neg2 b195) b19
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b123 : ¬ v 123 := u3x0 h.g23.c3265 (neg2 b89) b51
  have b43 : v 43 := u3x2 h.g22.c3148 (neg2 b107) (neg2 b87)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b3 : v 3 := u7x0 (d13271 v h) b9 b42 b41 (neg2 b58) (neg2 b61) b2
  exact u4x4 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49) (neg2 b53)

theorem d13768 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 230 ∨ v 58 ∨ ¬ v 5 ∨ ¬ v 59 ∨ v 57 ∨ v 67 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b11 : ¬ v 11 := u7x5 (d13373 v h) b57 (neg2 b5) (neg2 b43) b230 b58 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b45 : ¬ v 45 := u4x1 h.g8.c743 (neg2 b43) (neg2 b59) (neg2 b61)
  have b68 : ¬ v 68 := u4x0 (d13565 v h) b4 b11 b2
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d13769 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u5x0 (d13765 v h) (neg2 b59) b4 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u5x0 (d13767 v h) (neg2 b59) b4 (neg2 b72) (neg2 b1)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b43 : ¬ v 43 := u10x0 (d13768 v h) b230 b58 (neg2 b5) (neg2 b59) b57 b67 b4 (neg2 b61) (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  have b10 : ¬ v 10 := u4x1 h.g4.c351 (neg2 b6) (neg2 b59) (neg2 b61)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  exact u5x5 h.g10.c1085 b3 b10 b66 b67 (neg2 b72)

theorem d13770 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b11 : ¬ v 11 := u6x2 (d13620 v h) (neg2 b6) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  have b10 : v 10 := u5x2 (d13264 v h) (neg2 b72) b4 b3 b2
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : v 273 := u7x0 (d13484 v h) b16 b3 b4 (neg2 b15) b11 (neg2 b1)
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d13771 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 41 ∨ v 6 ∨ v 21 ∨ v 163 ∨ ¬ v 58 ∨ v 57 ∨ v 4 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b53 : ¬ v 53 := u7x1 (d13295 v h) b3 b57 b225 b37 b41 (neg2 b1)
  exact u5x5 h.g41.c5320 b21 b37 b163 b53 b235

theorem d13774 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 106 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b95 : v 95 := u2x1 h.g31.c3971 (neg2 b233)
  have b19 : v 19 := u3x2 h.g31.c3974 (neg2 b233) (neg2 b75)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  exact u2x2 h.g22.c3127 (neg2 b105) b73

theorem d13775 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 198 ∨ v 196 ∨ v 106 ∨ ¬ v 5 ∨ v 59 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b197 : ¬ v 197 := u3x0 h.g29.c3746 (neg2 b95) b59
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : v 19 := u3x2 h.g28.c3726 (neg2 b195) (neg2 b73)
  exact u4x4 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17) (neg2 b19)

theorem d13776 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 198 ∨ v 196 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13777 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u5x0 (d13770 v h) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b59 : ¬ v 59 := u4x0 (d13769 v h) b4 (neg2 b72) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b233 : ¬ v 233 := u5x0 (d13774 v h) b106 (neg2 b5) b59 (neg2 b1)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b3 : v 3 := u10x0 (d13771 v h) b41 b6 b21 b163 (neg2 b58) b57 b4 (neg2 b61) (neg2 b1)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b195 : v 195 := u7x4 (d11410 v h) b6 (neg2 b70) b198 b19 (neg2 b199) b105
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b123 : ¬ v 123 := u3x0 h.g23.c3265 (neg2 b89) b51
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b9 : ¬ v 9 := u4x1 h.g1.c144 (neg2 b1) (neg2 b49) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c312 (neg2 b3) (neg2 b49) (neg2 b53)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  exact u6x6 (d13766 v h) b10 b206 b242 b136 (neg2 b72) b2

theorem d13778 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x0 (d13769 v h) b4 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b6 : ¬ v 6 := u5x0 (d13770 v h) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b3 : v 3 := u10x0 (d13771 v h) b41 b6 b21 b163 (neg2 b58) b57 b4 (neg2 b61) (neg2 b1)
  have b95 : ¬ v 95 := u7x0 (d13775 v h) b198 b196 b106 (neg2 b5) b59 (neg2 b1)
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b19 : v 19 := u5x0 (d13777 v h) (neg2 b5) b4 (neg2 b72) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b68 : v 68 := u7x0 (d8699 v h) b67 b66 b41 b17 (neg2 b43) (neg2 b19)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u7x7 (d10463 v h) (neg2 b11) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)

theorem d13779 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d13778 v h) b4 (neg2 b72) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  exact u3x3 h.g25.c3480 (neg2 b156) (neg2 b91) b50

theorem d13780 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 5 ∨ v 163 ∨ ¬ v 58 ∨ v 59 ∨ v 231 ∨ ¬ v 156 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b95 : ¬ v 95 := u6x0 (d13605 v h) b198 b195 b105 b59 (neg2 b1)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13781 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 17 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 18 ∨ v 67 ∨ ¬ v 61 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d13782 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 (d13521 v h) b4 (neg2 b72) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b57 : ¬ v 57 := u4x0 (d13760 v h) b4 (neg2 b72) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b59 : ¬ v 59 := u4x0 (d13769 v h) b4 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b5 : ¬ v 5 := u4x0 (d13778 v h) b4 (neg2 b72) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b6 : v 6 := u4x0 (d13779 v h) b4 (neg2 b72) (neg2 b1)
  have b68 : ¬ v 68 := u9x0 (d13780 v h) b5 b163 (neg2 b58) b59 b231 (neg2 b156) (neg2 b61) (neg2 b1)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b19 : ¬ v 19 := u8x0 (d13527 v h) b67 (neg2 b18) (neg2 b6) b68 b5 (neg2 b58) (neg2 b1)
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b50 : ¬ v 50 := u8x0 (d13781 v h) (neg2 b17) b68 (neg2 b58) (neg2 b18) b67 (neg2 b61) b66
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b53 : v 53 := u5x3 h.g40.c5266 b21 b127 b163 b235
  have b9 : ¬ v 9 := u6x1 (d13281 v h) (neg2 b53) b34 (neg2 b58) (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b10 : v 10 := u6x0 (d13766 v h) b206 b242 b136 (neg2 b72) b2
  have b3 : ¬ v 3 := u4x0 h.g3.c312 (neg2 b10) (neg2 b49) (neg2 b53)
  have b11 : v 11 := u8x6 (d13483 v h) b9 b3 b4 b5 (neg2 b6) (neg2 b10) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g19.c2512 b50 b69 b54 b71 (neg2 b92)

theorem d13783 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 6 ∨ v 68 ∨ v 50 ∨ v 67 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b58 : ¬ v 58 := u7x5 (d13561 v h) b68 b3 (neg2 b4) b67 (neg2 b18) b66
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d13784 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 156 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b6 : v 6 := u3x2 h.g29.c3749 (neg2 b198) (neg2 b72)
  have b3 : v 3 := u9x0 (d13783 v h) (neg2 b6) b68 b50 b67 (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u7x5 (d13523 v h) (neg2 b4) (neg2 b3) b67 (neg2 b18) b68 b66
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b34 : v 34 := u5x1 h.g35.c4437 b2 (neg2 b158) b50 b58
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  exact u7x7 (d8403 v h) b68 b33 b66 (neg2 b34) (neg2 b18) b17 b67

theorem d13785 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 68 ∨ ¬ v 50 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 4 ∨ ¬ v 72 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c206 (neg2 b4) (neg2 b18) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  exact u4x4 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b49) (neg2 b50)

theorem d13786 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 50 ∨ v 67 ∨ ¬ v 18 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u8x0 (d13785 v h) b68 (neg2 b50) b67 (neg2 b18) (neg2 b4) (neg2 b72) b66
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50) (neg2 b53)

theorem d13787 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 235 ∨ v 230 ∨ v 58 ∨ ¬ v 50 ∨ v 67 ∨ ¬ v 18 ∨ v 127 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b10 : v 10 := u5x1 h.g10.c1085 b3 b66 b67 (neg2 b72)
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b163 : v 163 := u5x2 h.g40.c5266 b21 b127 b53 b235
  have b45 : v 45 := u5x2 h.g40.c5284 b21 b127 b53 b235
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b57 : ¬ v 57 := u4x2 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d13788 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 235 ∨ ¬ v 68 ∨ ¬ v 50 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 4 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b163 : v 163 := u5x2 h.g40.c5266 b21 b127 b53 b235
  have b45 : v 45 := u5x2 h.g40.c5284 b21 b127 b53 b235
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u6x6 (d8405 v h) (neg2 b68) (neg2 b199) b43 b51 (neg2 b163) b5

theorem d13789 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 156 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b50 : v 50 := u6x0 (d13784 v h) (neg2 b156) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b68 : v 68 := u6x0 (d13786 v h) (neg2 b50) b67 (neg2 b18) (neg2 b72) (neg2 b1)
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b17 : ¬ v 17 := u10x0 (d13787 v h) b235 b230 b58 (neg2 b50) b67 (neg2 b18) b127 (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u8x0 (d13788 v h) b235 (neg2 b68) (neg2 b50) (neg2 b18) b5 (neg2 b4) (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b41 : v 41 := u4x2 (d8017 v h) b17 b235 b49
  have b6 : v 6 := u3x2 (d12717 v h) (neg2 b163) b261
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u6x6 (d8405 v h) (neg2 b68) (neg2 b199) b43 b51 (neg2 b163) b5

theorem d13790 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 18 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b136 : v 136 := u6x3 (d13766 v h) b10 b206 b242 (neg2 b72) b2
  exact u4x4 h.g24.c3349 (neg2 b136) b133 b134 b135

theorem d13791 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 10 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b136 : v 136 := u6x3 (d13766 v h) b10 b206 b242 (neg2 b72) b2
  exact u4x4 h.g24.c3349 (neg2 b136) b133 b134 b135

theorem d13792 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 10 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b6 : v 6 := u6x0 (d13762 v h) b5 (neg2 b59) (neg2 b18) (neg2 b72) (neg2 b1)
  have b19 : ¬ v 19 := u6x0 (d13763 v h) b5 (neg2 b59) b57 (neg2 b18) b2
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b244 : ¬ v 244 := u8x2 (d13418 v h) (neg2 b9) (neg2 b4) (neg2 b6) b10 b58 (neg2 b61) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b291 : ¬ v 291 := u2x0 h.g47.c6677 b244
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d13793 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 235 ∨ ¬ v 244 ∨ ¬ v 21 ∨ v 10 ∨ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b17 : ¬ v 17 := u4x0 h.g5.c480 (neg2 b21) (neg2 b57) (neg2 b61)
  have b41 : ¬ v 41 := u4x0 h.g8.c732 (neg2 b45) (neg2 b57) (neg2 b61)
  exact u4x4 (d8014 v h) b17 b235 b41 (neg2 b189)

theorem d13794 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b136 : ¬ v 136 := u6x0 (d13792 v h) b10 (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b34 : v 34 := u8x0 (d13793 v h) b235 (neg2 b244) (neg2 b21) b10 b58 (neg2 b61) b2
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b9 : ¬ v 9 := u8x0 (d13418 v h) (neg2 b4) (neg2 b244) (neg2 b6) b10 b58 (neg2 b61) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b83 : ¬ v 83 := u3x1 h.g32.c4034 (neg2 b242) b37
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  exact u3x3 h.g28.c3736 (neg2 b196) (neg2 b82) b35

theorem d13795 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b10 : v 10 := u5x0 (d13794 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b156 : ¬ v 156 := u6x1 (d13789 v h) b58 (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b42)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b41 : v 41 := u5x0 h.g17.c2143 b45 b66 b67 b48
  have b3 : ¬ v 3 := u4x0 h.g3.c281 (neg2 b4) (neg2 b41) (neg2 b42)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : ¬ v 34 := u4x1 h.g7.c617 (neg2 b33) (neg2 b41) (neg2 b42)
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b50)
  exact u5x5 h.g19.c2468 b49 b53 b66 b67 b56

theorem d13796 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b17 : v 17 := u5x0 (d13795 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b186 : ¬ v 186 := u2x1 (d12927 v h) b3
  have b10 : v 10 := u5x0 (d13794 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b68 : v 68 := u5x4 h.g19.c2469 b49 b53 b66 (neg2 b91)
  exact u8x8 (d13788 v h) (neg2 b10) b235 (neg2 b68) (neg2 b50) (neg2 b18) b5 (neg2 b4) (neg2 b1)

theorem d13797 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b10 : v 10 := u5x0 (d13794 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b17 : v 17 := u5x0 (d13795 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x0 (d13796 v h) (neg2 b18) b5 (neg2 b72) (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d13798 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 10 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b3 : ¬ v 3 := u6x1 (d13402 v h) (neg2 b10) (neg2 b6) b58 (neg2 b61) (neg2 b1)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  exact u2x2 (d12924 v h) b3 (neg2 b153)

theorem d13799 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b18 : ¬ v 18 := u4x0 (d13797 v h) b5 (neg2 b72) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b34 : ¬ v 34 := u5x0 (d13798 v h) (neg2 b10) b5 (neg2 b72) (neg2 b1)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b3 : ¬ v 3 := u4x0 h.g4.c340 (neg2 b10) (neg2 b57) (neg2 b61)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b45 : ¬ v 45 := u4x1 h.g8.c732 (neg2 b41) (neg2 b57) (neg2 b61)
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b21 : ¬ v 21 := u4x1 h.g5.c480 (neg2 b17) (neg2 b57) (neg2 b61)
  exact u5x5 h.g40.c5285 b21 b127 b45 b53 (neg2 b244)

theorem d13800 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 355 ∨ v 327 ∨ v 383 ∨ ¬ v 21 ∨ v 266 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  exact u4x4 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b57) (neg2 b61)

theorem d13801 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : ¬ v 18 := u4x0 (d13797 v h) b5 (neg2 b72) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u4x0 (d13799 v h) b5 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b135 : ¬ v 135 := u3x0 h.g24.c3343 (neg2 b72) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b189 : ¬ v 189 := u7x0 (d13800 v h) b355 b327 b383 (neg2 b21) b266 (neg2 b61)
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b6 : v 6 := u6x0 (d13628 v h) b5 (neg2 b34) b58 (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b136 : ¬ v 136 := u4x0 h.g24.c3349 b133 b134 b135
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  have b242 : v 242 := u6x2 (d13766 v h) b10 b206 b136 (neg2 b72) b2
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b59 : v 59 := u3x2 h.g22.c3150 (neg2 b107) (neg2 b95)
  have b43 : ¬ v 43 := u4x0 h.g8.c743 (neg2 b45) (neg2 b59) (neg2 b61)
  have b41 : v 41 := u6x2 (d11087 v h) (neg2 b1) b43 b35 (neg2 b6) (neg2 b3)
  have b225 : v 225 := u5x4 h.g36.c4682 b5 b35 b43 b189
  have b17 : ¬ v 17 := u4x0 h.g5.c424 (neg2 b21) (neg2 b41) (neg2 b45)
  exact u8x8 (d10705 v h) b18 b311 b367 b339 (neg2 b225) b17 b5 (neg2 b158)

theorem d13802 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 3 ∨ v 67 ∨ v 194 ∨ v 156 ∨ ¬ v 4 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b48 : v 48 := u5x2 h.g44.c6174 b16 b122 b194 b64
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u4x4 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b42) (neg2 b48)

theorem d13803 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d13797 v h) b5 (neg2 b72) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u4x0 (d13799 v h) b5 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b58 : v 58 := u4x0 (d13801 v h) b5 (neg2 b72) (neg2 b1)
  have b34 : ¬ v 34 := u9x0 (d13802 v h) (neg2 b58) (neg2 b3) b67 b194 b156 (neg2 b4) (neg2 b61) b2
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b6 : v 6 := u5x0 h.g11.c1181 b10 (neg2 b70) b14 (neg2 b72)
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b230 : v 230 := u5x4 h.g40.c5197 b10 b122 b45 b194
  have b35 : v 35 := u6x3 (d11087 v h) (neg2 b1) b43 b41 (neg2 b6) (neg2 b3)
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d13804 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 68 ∨ ¬ v 58 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 4 ∨ ¬ v 61 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  exact u5x5 h.g17.c2141 b41 b45 b66 b67 b68

theorem d13805 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 252 ∨ v 180 ∨ v 143 ∨ v 116 ∨ ¬ v 13 ∨ v 142 ∨ v 114 ∨ ¬ v 267 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b143 : ¬ v 143 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  exact u3x3 h.g45.c6485 (neg2 b267) (neg2 b216) b23

theorem d13806 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u4x0 (d13797 v h) b5 (neg2 b72) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : ¬ v 10 := u4x0 (d13799 v h) b5 (neg2 b72) (neg2 b1)
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b58 : v 58 := u4x0 (d13801 v h) b5 (neg2 b72) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b34 : ¬ v 34 := u9x0 (d13802 v h) (neg2 b58) (neg2 b3) b67 b194 b156 (neg2 b4) (neg2 b61) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b68 : ¬ v 68 := u4x0 (d13803 v h) b5 (neg2 b72) (neg2 b1)
  have b42 : ¬ v 42 := u8x0 (d13804 v h) b68 (neg2 b58) (neg2 b3) b67 (neg2 b4) (neg2 b61) b66
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b6 : v 6 := u5x0 h.g11.c1181 b10 (neg2 b70) b14 (neg2 b72)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b81 : v 81 := u10x0 (d13805 v h) b252 b180 b143 b116 (neg2 b13) b142 b114 (neg2 b267) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b153 : ¬ v 153 := u4x1 (d13273 v h) b59 b57 (neg2 b199)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  exact u5x5 h.g36.c4669 b5 b35 b153 (neg2 b199) b59

theorem d13807 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 14 ∨ v 39 ∨ v 74 ∨ v 35 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b105 : ¬ v 105 := u3x0 h.g22.c3131 (neg2 b81) b35
  have b195 : ¬ v 195 := u3x0 h.g28.c3728 (neg2 b81) b35
  have b231 : ¬ v 231 := u3x0 h.g31.c3960 (neg2 b81) b35
  have b159 : ¬ v 159 := u3x0 h.g26.c3496 (neg2 b81) b35
  have b76 : v 76 := u5x4 h.g16.c1957 b35 (neg2 b81) b74 b39
  have b249 : ¬ v 249 := u3x0 h.g32.c4076 (neg2 b81) b39
  have b213 : ¬ v 213 := u3x0 h.g30.c3844 (neg2 b81) b39
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b339 : ¬ v 339 := u2x0 h.g51.c7075 b216
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b17 : v 17 := u2x1 (d8076 v h) (neg2 b337)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b127 : ¬ v 127 := u3x1 h.g51.c7062 (neg2 b337) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b10 : v 10 := u5x1 h.g10.c1091 b3 b66 b14 (neg2 b72)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b61)
  have b160 : ¬ v 160 := u3x0 h.g26.c3505 (neg2 b90) b51
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b21 : ¬ v 21 := u4x1 h.g5.c480 (neg2 b17) (neg2 b57) (neg2 b61)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d13809 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 13 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b37 : ¬ v 37 := u4x1 h.g8.c676 (neg2 b33) (neg2 b57) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57)
  have b40 : v 40 := u5x4 h.g16.c1986 b35 b37 b74 b39
  have b64 : v 64 := u5x4 h.g21.c2934 b59 (neg2 b93) b74 b63
  exact u4x4 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57) (neg2 b64)

theorem d13810 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 13 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u6x0 (d13809 v h) (neg2 b13) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b338 : ¬ v 338 := u2x0 h.g51.c7067 b180
  have b81 : ¬ v 81 := u7x0 (d13807 v h) b14 b39 b74 b35 (neg2 b72) (neg2 b1)
  have b141 : ¬ v 141 := u2x0 h.g24.c3375 b81
  have b144 : ¬ v 144 := u4x0 h.g25.c3399 b141 b142 b143
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b213 : v 213 := u4x1 h.g30.c3863 (neg2 b216) b214 b215
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b89 : v 89 := u2x1 h.g30.c3839 (neg2 b213)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b40 : v 40 := u5x4 h.g16.c1932 b35 b73 b74 b39
  have b56 : v 56 := u5x4 h.g19.c2582 b51 b73 b74 b55
  exact u4x4 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49) (neg2 b56)

theorem d13811 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b14 : v 14 := u6x0 (d13810 v h) (neg2 b13) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b14)
  have b3 : ¬ v 3 := u4x2 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b14)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b40 : v 40 := u5x4 h.g16.c1932 b35 b73 b74 b39
  have b71 : ¬ v 71 := u5x3 h.g10.c1124 b6 b73 (neg2 b70) (neg2 b72)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : v 11 := u4x3 (d7864 v h) b71 b2 b15
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b197 : v 197 := u5x1 (d11454 v h) (neg2 b113) b196 b198 b35
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  exact u4x4 (d7999 v h) b49 b235 b17 b163

theorem d13812 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 49 ∨ ¬ v 51 ∨ v 188 ∨ ¬ v 76 ∨ v 187 ∨ v 22 ∨ ¬ v 19 ∨ v 39 ∨ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b187 : ¬ v 187 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b185 : ¬ v 185 := u2x0 h.g28.c3657 b89
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b186 : ¬ v 186 := u2x1 (d12927 v h) b3
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b189 : ¬ v 189 := u5x0 h.g28.c3689 b185 b186 b187 b188
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d13813 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 83 ∨ ¬ v 76 ∨ v 84 ∨ v 22 ∨ ¬ v 19 ∨ v 39 ∨ v 13 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b188 : ¬ v 188 := u3x0 h.g28.c3684 (neg2 b76) b17
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b3 : v 3 := u11x0 (d13812 v h) b49 (neg2 b51) b188 (neg2 b76) b187 b22 (neg2 b19) b39 b13 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b81 : v 81 := u4x0 h.g15.c1761 b82 b83 b84
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  exact u3x3 h.g47.c6680 (neg2 b291) (neg2 b235) b35

theorem d13814 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 14 ∨ ¬ v 40 ∨ v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b84 : ¬ v 84 := u5x4 h.g16.c1931 b35 b73 b74 b39
  have b76 : v 76 := u5x4 h.g16.c1930 b35 b73 b74 b39
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b59 : ¬ v 59 := u4x2 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c43 (neg2 b5) (neg2 b19) (neg2 b21)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b51 : ¬ v 51 := u11x0 (d13813 v h) b83 (neg2 b76) b84 b22 (neg2 b19) b39 b13 (neg2 b33) (neg2 b72) (neg2 b1)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b10 : v 10 := u6x0 (d13766 v h) b206 b242 b136 (neg2 b72) b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b64 : v 64 := u5x4 h.g21.c2907 b59 b73 b74 b63
  exact u4x4 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57) (neg2 b64)

theorem d13815 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 59 ∨ v 206 ∨ v 73 ∨ ¬ v 14 ∨ ¬ v 40 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b64 : ¬ v 64 := u4x3 h.g8.c679 (neg2 b33) (neg2 b40) (neg2 b57)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b63 : v 63 := u5x3 h.g21.c2907 b59 b73 b74 b64
  have b10 : v 10 := u6x0 (d13766 v h) b206 b242 b136 (neg2 b72) b2
  exact u4x4 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61) (neg2 b63)

theorem d13816 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 206 ∨ v 17 ∨ ¬ v 14 ∨ ¬ v 40 ∨ v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b382 : ¬ v 382 := u2x0 h.g55.c7432 b148
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b57 : ¬ v 57 := u10x0 (d13815 v h) b59 b206 b73 (neg2 b14) (neg2 b40) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b189 : v 189 := u5x3 h.g42.c5804 b13 b39 b153 b63
  exact u4x4 (d7998 v h) (neg2 b189) b17 b57 b163

theorem d13818 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 57 ∨ v 224 ∨ v 223 ∨ v 17 ∨ v 39 ∨ v 13 ∨ ¬ v 33 ∨ ¬ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b224 : ¬ v 224 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b222 : ¬ v 222 := u4x0 (d8391 v h) b58 b17 b105
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b34 : v 34 := u5x1 h.g35.c4431 b2 (neg2 b158) b189 b58
  have b3 : ¬ v 3 := u4x0 h.g3.c253 (neg2 b4) (neg2 b33) (neg2 b34)
  have b153 : v 153 := u5x2 h.g42.c5802 b13 b39 b189 b225
  exact u2x2 (d12924 v h) b3 (neg2 b153)

theorem d13819 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 17 ∨ ¬ v 14 ∨ ¬ v 40 ∨ v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : v 76 := u5x4 h.g16.c1930 b35 b73 b74 b39
  have b21 : v 21 := u5x1 h.g12.c1332 b17 b66 (neg2 b75) (neg2 b76)
  have b224 : ¬ v 224 := u3x0 h.g30.c3916 (neg2 b76) b17
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u8x0 (d13814 v h) (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b365 : ¬ v 365 := u2x0 h.g54.c7291 b148
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b59 : v 59 := u10x0 (d13816 v h) b206 b17 (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b58 : v 58 := u10x0 (d13818 v h) b57 b224 b223 b17 b39 b13 (neg2 b33) (neg2 b4) b2
  have b18 : ¬ v 18 := u4x0 h.g5.c486 (neg2 b21) (neg2 b58) (neg2 b61)
  have b6 : ¬ v 6 := u4x1 h.g4.c344 (neg2 b4) (neg2 b58) (neg2 b59)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b155 : v 155 := u6x4 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) (neg2 b75)
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b43 : v 43 := u5x2 h.g37.c4769 b6 b35 b51 b230
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : ¬ v 42 := u4x0 h.g8.c736 (neg2 b43) (neg2 b58) (neg2 b59)
  exact u3x3 (d12721 v h) b42 b101 (neg2 b86)

theorem d13820 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 14 ∨ ¬ v 40 ∨ v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b19 : ¬ v 19 := u8x0 (d13814 v h) (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b76 : v 76 := u5x4 h.g16.c1930 b35 b73 b74 b39
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b51 : v 51 := u9x0 (d13819 v h) b17 (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b6 : v 6 := u7x0 (d11410 v h) (neg2 b70) b198 b19 b195 (neg2 b199) b105
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b50 : ¬ v 50 := u4x2 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b51)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  exact u3x3 (d12737 v h) b50 b101 (neg2 b90)

theorem d13821 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 76 ∨ ¬ v 17 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  exact u6x6 (d13390 v h) b230 b194 b3 b12 (neg2 b11) (neg2 b1)

theorem d13822 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 17 ∨ v 19 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b6 : ¬ v 6 := u7x0 (d13821 v h) (neg2 b76) (neg2 b17) (neg2 b11) (neg2 b33) (neg2 b72) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b69 : ¬ v 69 := u3x1 h.g28.c3725 (neg2 b195) b6
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b18 : v 18 := u5x0 h.g12.c1377 b69 b22 (neg2 b75) (neg2 b76)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  exact u5x5 h.g35.c4437 b2 b34 (neg2 b158) b50 b58

theorem d13823 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 40 ∨ v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b15 : ¬ v 15 := u4x1 h.g1.c91 (neg2 b1) (neg2 b33) (neg2 b40)
  have b11 : v 11 := u4x0 (d7870 v h) b13 b15 b2
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b19 : ¬ v 19 := u8x0 (d13814 v h) (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b17 : v 17 := u8x0 (d13820 v h) (neg2 b14) (neg2 b40) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b24 : ¬ v 24 := u4x1 h.g4.c399 (neg2 b17) (neg2 b33) (neg2 b40)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b76 : ¬ v 76 := u7x0 (d13822 v h) (neg2 b17) b19 (neg2 b11) (neg2 b33) (neg2 b72) (neg2 b1)
  have b73 : v 73 := u5x1 h.g16.c1930 b35 b74 b39 b76
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b18 : v 18 := u5x0 h.g12.c1405 (neg2 b73) b22 (neg2 b75) b24
  have b57 : ¬ v 57 := u4x2 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b61)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g2.c197 (neg2 b4) (neg2 b17) (neg2 b18)
  have b10 : v 10 := u4x1 (d13791 v h) b21 (neg2 b72) (neg2 b1)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  exact u10x10 (d13434 v h) b3 b62 (neg2 b61) b57 b69 (neg2 b73) (neg2 b5) (neg2 b10) b58 (neg2 b1)

theorem d13824 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 13 ∨ ¬ v 72 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u6x6 (d13626 v h) b14 b13 b250 b249 (neg2 b72) (neg2 b70)

theorem d13825 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b40 : ¬ v 40 := u7x1 (d13823 v h) (neg2 b14) b39 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b37 : v 37 := u5x1 h.g16.c1986 b35 b74 b39 b40
  have b73 : v 73 := u5x1 h.g16.c1932 b35 b74 b39 b40
  have b57 : ¬ v 57 := u4x2 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b61)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : v 10 := u4x1 (d13791 v h) b21 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b34 : ¬ v 34 := u4x2 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b37)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d13826 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 23 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b39 : v 39 := u5x0 (d13825 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b39)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b3 : ¬ v 3 := u4x0 h.g3.c258 (neg2 b14) (neg2 b33) (neg2 b39)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : v 127 := u5x1 h.g43.c5936 b23 b47 b55 b63
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d13827 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b39 : v 39 := u5x0 (d13825 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g3.c258 (neg2 b14) (neg2 b33) (neg2 b39)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b58 : v 58 := u6x0 (d13826 v h) b23 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b67 : v 67 := u5x3 h.g10.c1085 b3 b10 b66 (neg2 b72)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  exact u6x6 (d13766 v h) b10 b206 b242 b136 (neg2 b72) b2

theorem d13828 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 235 ∨ ¬ v 244 ∨ v 230 ∨ v 34 ∨ v 3 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b18 : ¬ v 18 := u4x1 (d13790 v h) (neg2 b58) (neg2 b72) (neg2 b1)
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b67 : v 67 := u5x3 h.g10.c1085 b3 b10 b66 (neg2 b72)
  have b194 : ¬ v 194 := u5x3 h.g35.c4513 b18 b34 (neg2 b158) b235
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b41 : v 41 := u5x2 h.g33.c4140 b3 b122 b194 b230
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b9 : v 9 := u3x2 h.g32.c4030 (neg2 b242) (neg2 b67)
  exact u4x4 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41) (neg2 b45)

theorem d13829 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u5x0 (d13811 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b39 : v 39 := u5x0 (d13825 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x0 h.g3.c258 (neg2 b14) (neg2 b33) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b39)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b17 : ¬ v 17 := u5x0 (d13827 v h) b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b113 : v 113 := u4x0 (d7938 v h) b116 b115 b114
  have b81 : v 81 := u2x1 h.g23.c3193 (neg2 b113)
  have b291 : v 291 := u4x3 h.g47.c6685 (neg2 b81) b289 b290
  have b244 : v 244 := u2x1 h.g47.c6677 (neg2 b291)
  have b235 : ¬ v 235 := u3x1 h.g47.c6680 (neg2 b291) b35
  have b58 : ¬ v 58 := u8x0 (d13828 v h) b235 (neg2 b244) b230 b34 b3 (neg2 b72) (neg2 b1)
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b23 : v 23 := u6x1 (d13826 v h) b58 b74 (neg2 b33) (neg2 b72) (neg2 b1)
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b18 : ¬ v 18 := u4x2 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b23)
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d13830 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d13829 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b14 : v 14 := u4x0 (d13824 v h) b13 (neg2 b72) (neg2 b70)
  have b23 : ¬ v 23 := u4x3 h.g2.c208 (neg2 b4) (neg2 b14) (neg2 b18)
  have b3 : ¬ v 3 := u4x0 h.g3.c258 (neg2 b14) (neg2 b33) (neg2 b39)
  have b34 : ¬ v 34 := u4x2 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b39)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b127 : v 127 := u5x1 h.g43.c5936 b23 b47 b55 b63
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d13831 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 14 ∨ v 3 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b39 : ¬ v 39 := u4x0 (d13830 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d13829 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b50 : v 50 := u5x3 h.g35.c4437 b2 b34 (neg2 b158) b58
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b45 : ¬ v 45 := u4x1 h.g8.c732 (neg2 b41) (neg2 b57) (neg2 b61)
  have b6 : v 6 := u5x0 h.g37.c4714 b122 b43 (neg2 b199) b59
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  exact u5x5 h.g43.c5810 b13 b39 b153 b55 b63

theorem d13832 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 340 ∨ v 17 ∨ v 23 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b266 : v 266 := u3x2 (d10849 v h) b17 (neg2 b189)
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  exact u2x2 h.g51.c7067 (neg2 b338) b180

theorem d13833 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 18 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  exact u4x4 (d13791 v h) b21 b10 (neg2 b72) (neg2 b1)

theorem d13834 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 298 ∨ v 299 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b300 : v 300 := u4x3 h.g48.c6760 (neg2 b93) b298 b299
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u3x3 h.g48.c6755 (neg2 b300) (neg2 b199) b59

theorem d13835 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 3 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b186 : ¬ v 186 := u2x1 (d12927 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d13829 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b222 : ¬ v 222 := u2x0 h.g30.c3897 b94
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g4.c393 (neg2 b18) (neg2 b33) (neg2 b34)
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b187 : ¬ v 187 := u3x0 h.g28.c3676 (neg2 b75) b17
  have b37 : ¬ v 37 := u5x0 (d13833 v h) (neg2 b34) (neg2 b18) (neg2 b72) (neg2 b1)
  have b225 : ¬ v 225 := u5x0 h.g31.c3921 b221 b222 b223 b224
  have b189 : v 189 := u5x3 h.g39.c5152 b9 b37 b153 b225
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b185 : v 185 := u5x1 h.g28.c3689 (neg2 b189) b186 b187 b188
  have b49 : ¬ v 49 := u4x0 h.g9.c760 (neg2 b53) (neg2 b57) (neg2 b61)
  have b89 : v 89 := u2x1 h.g28.c3657 (neg2 b185)
  exact u2x2 (d7930 v h) (neg2 b89) b49

theorem d13836 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d13829 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : ¬ v 34 := u5x0 (d13835 v h) b3 (neg2 b33) (neg2 b72) (neg2 b1)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b194 : ¬ v 194 := u5x3 h.g35.c4434 b2 b34 (neg2 b158) b58
  have b14 : ¬ v 14 := u6x1 (d13831 v h) b34 b3 (neg2 b33) (neg2 b72) (neg2 b1)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b13 : v 13 := u6x1 (d13626 v h) b14 b250 b249 (neg2 b72) (neg2 b70)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d13837 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : v 74 := u4x0 (d13829 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b58 : ¬ v 58 := u4x0 (d13790 v h) (neg2 b18) (neg2 b72) (neg2 b1)
  have b3 : v 3 := u4x0 (d13836 v h) (neg2 b33) (neg2 b72) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g2.c197 (neg2 b3) (neg2 b4) (neg2 b18)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b34 : ¬ v 34 := u4x3 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b189 : v 189 := u5x3 h.g35.c4431 b2 b34 (neg2 b158) b58
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  exact u3x3 (d10849 v h) b17 (neg2 b189) b266

theorem d13838 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 50 ∨ ¬ v 189 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  exact u4x4 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17) (neg2 b19)

theorem d13839 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 34 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b3 : ¬ v 3 := u5x0 (d13838 v h) (neg2 b50) (neg2 b189) (neg2 b72) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b15 : v 15 := u4x2 (d7864 v h) b71 b2 b11
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d13840 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 34 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b189 : ¬ v 189 := u4x0 (d13839 v h) b34 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  exact u4x4 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d13841 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 63 ∨ v 73 ∨ ¬ v 43 ∨ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b61)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b76 : v 76 := u5x4 h.g21.c2905 b59 b73 b74 b63
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  exact u6x6 (d12146 v h) b18 b154 (neg2 b158) (neg2 b76) b155 (neg2 b75)

theorem d13842 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b189 : ¬ v 189 := u4x0 (d13839 v h) b34 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b18 : ¬ v 18 := u4x1 (d13790 v h) (neg2 b58) (neg2 b72) (neg2 b1)
  have b3 : v 3 := u4x0 (d13840 v h) b34 (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b14 : v 14 := u5x3 h.g11.c1181 b6 b10 (neg2 b70) (neg2 b72)
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b45 : ¬ v 45 := u8x0 (d13841 v h) b63 b73 (neg2 b43) b18 (neg2 b58) (neg2 b61) (neg2 b1)
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  have b318 : ¬ v 318 := u3x0 h.g49.c6903 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d13843 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 39 ∨ ¬ v 53 ∨ ¬ v 194 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b18 : ¬ v 18 := u4x1 (d13790 v h) (neg2 b58) (neg2 b72) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  exact u5x5 h.g28.c3722 (neg2 b194) b190 b191 b192 b193

theorem d13844 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 208 ∨ ¬ v 53 ∨ v 10 ∨ ¬ v 194 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b14 : v 14 := u5x3 h.g11.c1181 b6 b10 (neg2 b70) (neg2 b72)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b58 : ¬ v 58 := u6x0 (d13843 v h) b39 (neg2 b53) (neg2 b194) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b95 : ¬ v 95 := u7x0 (d13775 v h) b198 b196 b106 (neg2 b5) b59 (neg2 b1)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  exact u2x2 h.g32.c4029 (neg2 b242) b95

theorem d13845 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 10 ∨ ¬ v 194 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b53 : v 53 := u5x3 h.g40.c5203 b10 b122 b45 b230
  have b208 : ¬ v 208 := u5x3 h.g40.c5200 b10 b122 b45 b230
  have b6 : v 6 := u7x0 (d13844 v h) b208 (neg2 b53) b10 (neg2 b194) (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b14 : v 14 := u5x3 h.g10.c1091 b3 b10 b66 (neg2 b72)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b58 : ¬ v 58 := u6x0 (d13843 v h) b39 (neg2 b53) (neg2 b194) (neg2 b72) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b61)
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d13846 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 45 ∨ v 299 ∨ ¬ v 21 ∨ v 243 ∨ v 241 ∨ ¬ v 194 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b37 : ¬ v 37 := u5x0 (d13833 v h) (neg2 b34) (neg2 b18) (neg2 b72) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13847 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 194 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b243 : ¬ v 243 := u3x0 h.g32.c4039 (neg2 b72) b10
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b45 : v 45 := u6x0 (d13845 v h) b10 (neg2 b194) b230 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u9x0 (d13846 v h) (neg2 b45) b299 (neg2 b21) b243 b241 (neg2 b194) (neg2 b72) (neg2 b1)
  have b18 : ¬ v 18 := u4x1 (d13790 v h) (neg2 b58) (neg2 b72) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b273 : ¬ v 273 := u2x0 (d12929 v h) (neg2 b265)
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  exact u4x4 h.g32.c4045 (neg2 b244) b241 b242 b243

theorem d13848 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b10 : v 10 := u5x0 (d13847 v h) (neg2 b194) b230 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b3 : ¬ v 3 := u4x0 h.g4.c340 (neg2 b10) (neg2 b57) (neg2 b61)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b18 : v 18 := u5x0 h.g35.c4461 b127 (neg2 b158) (neg2 b194) b58
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  exact u3x3 h.g32.c4038 (neg2 b243) (neg2 b68) b9

theorem d13851 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 58 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b249 : ¬ v 249 := u2x0 h.g32.c4071 b93
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b194 : ¬ v 194 := u4x0 (d13848 v h) b230 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  have b13 : v 13 := u6x1 (d13626 v h) b14 b250 b249 (neg2 b72) (neg2 b70)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b35 : ¬ v 35 := u4x2 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b39)
  have b41 : ¬ v 41 := u4x2 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b47)
  have b43 : ¬ v 43 := u4x2 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b47)
  have b3 : v 3 := u5x0 h.g33.c4140 b122 b41 b194 b230
  have b6 : v 6 := u5x0 h.g37.c4712 b122 b43 (neg2 b199) b230
  exact u6x6 (d11087 v h) (neg2 b1) b43 b41 b35 (neg2 b6) (neg2 b3)

theorem d13852 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 18 ∨ v 67 ∨ v 116 ∨ ¬ v 40 ∨ ¬ v 10 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b205 : v 205 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : v 90 := u2x1 h.g29.c3789 (neg2 b205)
  have b82 : ¬ v 82 := u3x1 h.g29.c3794 (neg2 b205) b37
  have b50 : v 50 := u3x0 (d12737 v h) b101 (neg2 b90)
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b56 : ¬ v 56 := u4x3 h.g7.c657 (neg2 b34) (neg2 b40) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g3.c318 (neg2 b4) (neg2 b10) (neg2 b50)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b49 : v 49 := u5x0 h.g19.c2468 b53 b66 b67 b56
  exact u4x4 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d13853 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b194 : ¬ v 194 := u4x0 (d13848 v h) b230 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b39 : ¬ v 39 := u5x0 (d13851 v h) b58 b230 (neg2 b72) (neg2 b1)
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b40 : v 40 := u5x4 h.g15.c1824 b33 b37 b66 b39
  have b84 : ¬ v 84 := u5x4 h.g15.c1823 b33 b37 b66 b39
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b171 : ¬ v 171 := u3x0 h.g27.c3574 (neg2 b68) b9
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b169 : ¬ v 169 := u2x0 h.g26.c3557 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  have b205 : ¬ v 205 := u8x0 (d13852 v h) (neg2 b18) b67 b116 (neg2 b40) (neg2 b10) (neg2 b72) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g2.c206 (neg2 b4) (neg2 b10) (neg2 b18)
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b172 : v 172 := u7x3 (d13588 v h) b9 b206 b242 b241 b205 (neg2 b68)
  exact u4x4 h.g27.c3581 (neg2 b172) b169 b170 b171

theorem d13854 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 37 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b10 : ¬ v 10 := u4x0 (d13853 v h) b230 (neg2 b72) (neg2 b1)
  have b194 : ¬ v 194 := u4x0 (d13848 v h) b230 (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b40 : v 40 := u5x4 h.g15.c1824 b33 b37 b66 b39
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b16 : ¬ v 16 := u4x1 h.g3.c265 (neg2 b4) (neg2 b34) (neg2 b40)
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g7.c629 (neg2 b34) (neg2 b40) (neg2 b48)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b3 : v 3 := u5x0 h.g10.c1085 b10 b66 b67 (neg2 b72)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b11 : ¬ v 11 := u6x4 (d13648 v h) (neg2 b5) b230 b194 (neg2 b3) (neg2 b1)
  have b71 : ¬ v 71 := u5x3 h.g11.c1178 b6 b10 (neg2 b70) (neg2 b72)
  exact u4x4 (d7863 v h) b71 b2 b11 (neg2 b68)

theorem d13855 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 10 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u5x0 h.g10.c1091 b10 b66 b14 (neg2 b72)
  have b6 : v 6 := u5x0 h.g11.c1181 b10 (neg2 b70) b14 (neg2 b72)
  exact u4x4 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3) (neg2 b6)

theorem d13856 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u4x0 (d13853 v h) b230 (neg2 b72) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b14 : v 14 := u4x0 (d13855 v h) b10 (neg2 b72) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b37 : v 37 := u5x1 (d13854 v h) b39 b230 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b194 : ¬ v 194 := u4x0 (d13848 v h) b230 (neg2 b72) (neg2 b1)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b96 : ¬ v 96 := u3x1 h.g26.c3489 (neg2 b157) b58
  have b95 : v 95 := u4x2 h.g20.c2736 b93 b94 b96
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b59 : v 59 := u7x5 (d13775 v h) (neg2 b95) b198 b196 b106 (neg2 b5) (neg2 b1)
  exact u4x4 h.g8.c743 (neg2 b43) (neg2 b45) (neg2 b59) (neg2 b61)

theorem d13857 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b194 : ¬ v 194 := u4x0 (d13848 v h) b230 (neg2 b72) (neg2 b1)
  have b10 : ¬ v 10 := u4x0 (d13853 v h) b230 (neg2 b72) (neg2 b1)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b14 : v 14 := u4x0 (d13855 v h) b10 (neg2 b72) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b37 : v 37 := u5x1 (d13854 v h) b39 b230 (neg2 b72) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 h.g4.c402 (neg2 b21) (neg2 b34) (neg2 b37)
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b6 : v 6 := u4x0 (d13856 v h) b230 (neg2 b72) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b41 : v 41 := u5x2 h.g33.c4194 b3 b33 b194 b230
  have b17 : ¬ v 17 := u4x0 h.g5.c424 (neg2 b21) (neg2 b41) (neg2 b45)
  exact u12x12 (d10675 v h) b18 b113 b42 b194 b155 b227 b17 (neg2 b6) (neg2 b5) (neg2 b41) b3 (neg2 b1)

theorem d13860 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : v 230 := u3x0 (d13857 v h) (neg2 b72) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b206 : ¬ v 206 := u3x0 h.g29.c3802 (neg2 b83) b37
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b227 : ¬ v 227 := u2x0 h.g31.c3930 b94
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b207 : ¬ v 207 := u3x0 h.g29.c3806 (neg2 b68) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b18 : v 18 := u3x2 h.g31.c3941 (neg2 b228) (neg2 b75)
  have b67 : ¬ v 67 := u3x1 h.g31.c3939 (neg2 b228) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b205 : ¬ v 205 := u8x0 (d13852 v h) (neg2 b18) b67 b116 (neg2 b40) (neg2 b10) (neg2 b72) (neg2 b1)
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d13861 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 3 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b67 : v 67 := u5x3 h.g10.c1085 b3 b10 b66 (neg2 b72)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b206 : ¬ v 206 := u3x0 h.g29.c3798 (neg2 b67) b9
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  exact u6x6 (d13766 v h) b10 b206 b242 b136 (neg2 b72) b2

theorem d13862 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b10 : v 10 := u4x0 (d13861 v h) b3 (neg2 b72) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b6 : ¬ v 6 := u5x1 (d13860 v h) (neg2 b10) b3 (neg2 b72) (neg2 b1)
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b62 : ¬ v 62 := u5x0 (d13392 v h) (neg2 b5) b58 (neg2 b11) (neg2 b1)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b54 : v 54 := u5x3 h.g42.c5593 b22 b127 b163 b62
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d13863 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d13862 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b230 : v 230 := u3x0 (d13857 v h) (neg2 b72) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b58 : ¬ v 58 := u4x2 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b61)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b57 : ¬ v 57 := u4x2 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g0.c4 (neg2 b1) (neg2 b3) (neg2 b10)
  have b63 : ¬ v 63 := u4x3 h.g4.c360 (neg2 b10) (neg2 b14) (neg2 b61)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b180 : ¬ v 180 := u5x2 h.g43.c5813 b13 b39 b189 b63
  have b250 : ¬ v 250 := u2x0 h.g32.c4079 b94
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b216 : v 216 := u4x2 h.g42.c5747 b144 b180 b252
  exact u3x3 h.g46.c6551 (neg2 b275) (neg2 b216) b13

theorem d13864 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b10 : ¬ v 10 := u3x0 (d13863 v h) (neg2 b72) (neg2 b1)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b207 : ¬ v 207 := u3x0 h.g29.c3807 (neg2 b72) b10
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b3 : v 3 := u3x0 (d13862 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b230 : v 230 := u3x0 (d13857 v h) (neg2 b72) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b9 : ¬ v 9 := u5x0 (d13393 v h) (neg2 b5) b58 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b93 : ¬ v 93 := u5x0 (d13834 v h) b298 b299 (neg2 b5) (neg2 b1)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b216 : ¬ v 216 := u3x1 h.g46.c6551 (neg2 b275) b13
  have b231 : ¬ v 231 := u2x0 h.g31.c3955 b93
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b356 : ¬ v 356 := u2x0 h.g53.c7216 b216
  have b91 : v 91 := u2x1 h.g29.c3797 (neg2 b206)
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b17 : v 17 := u4x2 (d7999 v h) b49 b235 b163
  have b195 : ¬ v 195 := u2x0 h.g28.c3723 b89
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d13865 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b61 : v 61 := u3x0 (d13754 v h) (neg2 b72) (neg2 b1)
  have b4 : v 4 := u3x0 (d13782 v h) (neg2 b72) (neg2 b1)
  have b5 : v 5 := u3x0 (d13806 v h) (neg2 b72) (neg2 b1)
  have b33 : ¬ v 33 := u3x0 (d13837 v h) (neg2 b72) (neg2 b1)
  have b34 : v 34 := u3x0 (d13842 v h) (neg2 b72) (neg2 b1)
  have b230 : v 230 := u3x0 (d13857 v h) (neg2 b72) (neg2 b1)
  have b3 : v 3 := u3x0 (d13862 v h) (neg2 b72) (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b10 : ¬ v 10 := u3x0 (d13863 v h) (neg2 b72) (neg2 b1)
  have b21 : v 21 := u4x0 (d13791 v h) b10 (neg2 b72) (neg2 b1)
  have b58 : v 58 := u3x0 (d13864 v h) (neg2 b72) (neg2 b1)
  have b18 : ¬ v 18 := u4x1 (d13790 v h) (neg2 b58) (neg2 b72) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b40 : v 40 := u5x4 h.g15.c1824 b33 b37 b66 b39
  have b339 : v 339 := u5x3 h.g52.c7091 (neg2 b75) b337 b338 b340
  have b64 : ¬ v 64 := u4x3 h.g8.c685 (neg2 b34) (neg2 b40) (neg2 b58)
  have b19 : v 19 := u3x2 h.g51.c7078 (neg2 b339) (neg2 b199)
  have b59 : v 59 := u5x0 h.g21.c2907 b73 b74 b63 b64
  exact u4x4 h.g5.c491 (neg2 b19) (neg2 b21) (neg2 b59) (neg2 b61)

theorem d13867 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 19 ∨ v 71 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d13868 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 59 ∨ ¬ v 57 ∨ ¬ v 69 ∨ v 22 ∨ v 73 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d13869 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 57 ∨ ¬ v 1 ∨ ¬ v 69 ∨ v 22 ∨ v 73 ∨ v 6 ∨ ¬ v 11 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u9x0 (d13868 v h) b59 (neg2 b57) (neg2 b69) b22 b73 b6 (neg2 b11) (neg2 b1)
  exact u2x2 (d7925 v h) (neg2 b69) b3

theorem d13870 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 198 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b19)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b69 : v 69 := u9x0 (d13867 v h) (neg2 b19) b71 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u8x8 (d13869 v h) b59 (neg2 b57) (neg2 b1) (neg2 b69) b22 b73 b6 (neg2 b11)

theorem d13871 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 198 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b19 : ¬ v 19 := u8x0 (d13870 v h) b198 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b195 : v 195 := u7x4 (d11410 v h) b6 (neg2 b70) b198 b19 (neg2 b199) b105
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : v 50 := u5x0 h.g19.c2538 (neg2 b89) b54 b71 b72
  have b57 : ¬ v 57 := u4x2 h.g9.c757 (neg2 b49) (neg2 b50) (neg2 b58)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b17 : ¬ v 17 := u4x0 h.g5.c449 (neg2 b18) (neg2 b49) (neg2 b50)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b55 : v 55 := u5x3 h.g19.c2625 b51 (neg2 b89) b54 b76
  have b3 : ¬ v 3 := u4x0 h.g3.c314 (neg2 b14) (neg2 b49) (neg2 b55)
  have b4 : ¬ v 4 := u4x0 h.g3.c320 (neg2 b14) (neg2 b50) (neg2 b55)
  exact u10x10 (d13771 v h) b3 b41 b6 b21 b163 (neg2 b58) b57 b4 (neg2 b61) (neg2 b1)

theorem d13872 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b19 : ¬ v 19 := u8x0 (d13870 v h) b198 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b195 : v 195 := u7x4 (d11410 v h) b6 (neg2 b70) b198 b19 (neg2 b199) b105
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b69 : ¬ v 69 := u3x1 h.g28.c3725 (neg2 b195) b6
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : v 50 := u5x0 h.g19.c2538 (neg2 b89) b54 b71 b72
  have b18 : ¬ v 18 := u8x0 (d13871 v h) b198 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b230 : ¬ v 230 := u3x1 h.g51.c7085 (neg2 b340) b18
  have b225 : ¬ v 225 := u3x1 h.g51.c7084 (neg2 b340) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b3 : v 3 := u5x0 h.g33.c4194 b33 b41 b194 b230
  exact u6x6 (d13648 v h) (neg2 b5) b230 b194 (neg2 b3) (neg2 b11) (neg2 b1)

theorem d13873 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ v 71 ∨ v 189 ∨ v 73 ∨ v 69 ∨ ¬ v 92 ∨ ¬ v 5 ∨ v 307 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2599 b51 b73 b54 (neg2 b92)
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  have b3 : ¬ v 3 := u4x0 h.g3.c314 (neg2 b14) (neg2 b49) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c768 (neg2 b50) (neg2 b55) (neg2 b58)
  have b4 : ¬ v 4 := u4x0 h.g3.c320 (neg2 b14) (neg2 b50) (neg2 b55)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b39 : v 39 := u5x1 h.g42.c5804 b13 b153 b189 b63
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b34 : ¬ v 34 := u4x0 h.g7.c656 (neg2 b39) (neg2 b50) (neg2 b55)
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d13874 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 69 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : v 198 := u7x0 (d13872 v h) (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : ¬ v 17 := u4x2 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b22)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b71 : ¬ v 71 := u5x3 h.g10.c1123 b6 b73 (neg2 b70) b76
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b49 : ¬ v 49 := u12x0 (d13873 v h) (neg2 b14) b71 b189 b73 b69 (neg2 b92) (neg2 b5) b307 b13 (neg2 b58) (neg2 b1)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u4x0 (d8000 v h) b49 b163 b17
  have b235 : v 235 := u4x1 (d7999 v h) b49 b17 b163
  have b9 : ¬ v 9 := u4x1 h.g2.c172 (neg2 b1) (neg2 b57) (neg2 b61)
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b153 : v 153 := u5x2 h.g39.c5152 b9 b37 b189 b225
  exact u3x3 h.g51.c7068 (neg2 b338) (neg2 b153) b17

theorem d13875 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 14 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b155 : v 155 := u8x2 (d13315 v h) (neg2 b42) b17 b41 (neg2 b18) (neg2 b58) (neg2 b61) b2
  have b48 : ¬ v 48 := u4x3 h.g5.c433 (neg2 b18) (neg2 b24) (neg2 b42)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b47 : v 47 := u5x3 h.g17.c2158 b41 b45 (neg2 b86) b48
  exact u4x4 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42) (neg2 b47)

theorem d13876 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 69 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b22 : ¬ v 22 := u8x0 (d13874 v h) b69 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b198 : v 198 := u7x0 (d13872 v h) (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b19 : ¬ v 19 := u9x1 (d13867 v h) b69 b71 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b14 : v 14 := u5x3 h.g10.c1126 b6 b73 (neg2 b70) b76
  have b17 : v 17 := u8x0 (d13875 v h) (neg2 b14) (neg2 b42) b41 (neg2 b18) (neg2 b58) (neg2 b61) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : v 49 := u10x0 (d13301 v h) b57 (neg2 b17) b69 b41 b71 b21 (neg2 b18) (neg2 b11) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d13877 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 57 ∨ ¬ v 17 ∨ v 41 ∨ v 21 ∨ ¬ v 18 ∨ v 69 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b49 : v 49 := u10x0 (d13301 v h) b57 (neg2 b17) b69 b41 b71 b21 (neg2 b18) (neg2 b11) (neg2 b1)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d13878 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b333 : ¬ v 333 := u2x0 h.g51.c7026 b144
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b22 : ¬ v 22 := u8x0 (d13874 v h) b69 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b43 : v 43 := u8x0 (d13240 v h) b21 b13 (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b173 : ¬ v 173 := u2x0 h.g27.c3582 b85
  have b73 : v 73 := u8x0 (d13876 v h) b69 (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b137 : ¬ v 137 := u3x0 h.g24.c3353 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  have b71 : v 71 := u9x0 (d13877 v h) b57 (neg2 b17) b41 b21 (neg2 b18) b69 (neg2 b11) (neg2 b1)
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b3 : v 3 := u10x0 (d13771 v h) b41 b6 b21 b163 (neg2 b58) b57 b4 (neg2 b61) (neg2 b1)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b336 : v 336 := u5x4 h.g51.c7058 (neg2 b71) b333 b334 b335
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b230 : ¬ v 230 := u3x1 h.g51.c7052 (neg2 b336) b4
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b248 : ¬ v 248 := u3x1 h.g51.c7056 (neg2 b336) b12
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b140 : v 140 := u4x0 h.g41.c5422 b176 b212 b248
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  exact u4x4 h.g24.c3374 (neg2 b140) b137 b138 b139

theorem d13879 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 22 ∨ ¬ v 73 ∨ ¬ v 107 ∨ v 12 ∨ ¬ v 69 ∨ ¬ v 198 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  exact u6x6 (d12555 v h) b80 b79 b22 b12 (neg2 b73) (neg2 b69)

theorem d13880 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 69 ∨ ¬ v 198 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b123 : ¬ v 123 := u3x0 h.g23.c3261 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b43 : v 43 := u7x0 (d13259 v h) (neg2 b73) (neg2 b5) b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b18 : v 18 := u5x0 h.g12.c1403 (neg2 b73) b22 (neg2 b75) b72
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b27 : v 27 := u7x0 (d13879 v h) b22 (neg2 b73) (neg2 b107) b12 (neg2 b69) (neg2 b198)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b126 : ¬ v 126 := u3x0 h.g24.c3289 (neg2 b92) b51
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d13881 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ v 73 ∨ ¬ v 3 ∨ ¬ v 92 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g19.c2599 b51 b73 b54 b55 (neg2 b92)

theorem d13882 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 22 ∨ v 73 ∨ ¬ v 69 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u8x8 (d13869 v h) b59 (neg2 b57) (neg2 b1) (neg2 b69) b22 b73 b6 (neg2 b11)

theorem d13883 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 14 ∨ v 76 ∨ v 73 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d13884 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 73 ∨ ¬ v 69 ∨ ¬ v 198 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b49 : ¬ v 49 := u8x0 (d13881 v h) (neg2 b14) b73 (neg2 b3) (neg2 b92) (neg2 b5) (neg2 b11) (neg2 b1)
  have b57 : ¬ v 57 := u8x0 (d13882 v h) b22 b73 (neg2 b69) (neg2 b5) b6 (neg2 b11) (neg2 b1)
  have b41 : ¬ v 41 := u8x0 (d13883 v h) (neg2 b14) b76 b73 (neg2 b3) (neg2 b5) (neg2 b11) (neg2 b1)
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b30 : ¬ v 30 := u5x2 (d11265 v h) (neg2 b1) b72 b71 (neg2 b25)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  exact u5x5 h.g15.c1704 b27 b73 b30 b31 b76

theorem d13886 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 173 ∨ v 209 ∨ v 137 ∨ v 245 ∨ ¬ v 198 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b245 : ¬ v 245 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u3x2 h.g29.c3750 (neg2 b198) (neg2 b76)
  have b22 : ¬ v 22 := u4x3 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b19)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  exact u8x8 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)

theorem d13887 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b198 : v 198 := u7x0 (d13872 v h) (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b69 : v 69 := u7x0 (d13878 v h) (neg2 b5) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b73 : ¬ v 73 := u9x0 (d13880 v h) (neg2 b69) (neg2 b198) (neg2 b5) b6 (neg2 b11) (neg2 b58) (neg2 b61) (neg2 b1)
  have b17 : ¬ v 17 := u8x0 (d13884 v h) b73 (neg2 b69) (neg2 b198) (neg2 b5) b6 (neg2 b11) (neg2 b1)
  have b76 : ¬ v 76 := u9x0 (d13886 v h) b173 b209 b137 b245 (neg2 b198) (neg2 b5) (neg2 b11) (neg2 b75)
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b49 : ¬ v 49 := u8x0 (d13881 v h) (neg2 b14) b73 (neg2 b3) (neg2 b92) (neg2 b5) (neg2 b11) (neg2 b1)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d13888 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 14 ∨ v 68 ∨ ¬ v 92 ∨ ¬ v 3 ∨ v 67 ∨ v 127 ∨ v 163 ∨ v 348 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b4 : ¬ v 4 := u7x0 (d13523 v h) (neg2 b3) b67 (neg2 b18) b68 (neg2 b58) b66
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b50 : ¬ v 50 := u8x0 (d13781 v h) (neg2 b17) b68 (neg2 b58) (neg2 b18) b67 (neg2 b61) b66
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b349 : ¬ v 349 := u2x0 h.g52.c7158 b216
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b49 : v 49 := u4x2 (d10029 v h) b50 (neg2 b225) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b350 : v 350 := u4x3 h.g53.c7174 (neg2 b87) b348 b349
  have b252 : ¬ v 252 := u5x4 h.g43.c5917 b23 b127 b163 b55
  exact u2x2 h.g52.c7166 (neg2 b350) b252

theorem d13889 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 68 ∨ ¬ v 3 ∨ v 67 ∨ ¬ v 58 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u8x8 (d13804 v h) (neg2 b42) b68 (neg2 b58) (neg2 b3) b67 (neg2 b4) (neg2 b61) b66

theorem d13890 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 155 ∨ v 5 ∨ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b76 : ¬ v 76 := u6x3 (d12146 v h) b18 b154 (neg2 b158) b155 (neg2 b75)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d13892 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 198 ∨ v 5 ∨ v 6 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b19 : v 19 := u7x3 (d11410 v h) b6 (neg2 b70) b198 b195 (neg2 b199) b105
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b34 : ¬ v 34 := u4x1 (d10305 v h) (neg2 b19) b5 (neg2 b18)
  have b59 : ¬ v 59 := u4x3 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b58)
  have b156 : ¬ v 156 := u3x0 h.g25.c3480 (neg2 b91) b50
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b49 : v 49 := u4x2 (d10029 v h) b50 (neg2 b225) b2
  have b42 : ¬ v 42 := u4x2 h.g5.c428 (neg2 b18) (neg2 b19) (neg2 b43)
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13893 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 3 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u6x0 (d13887 v h) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : v 155 := u5x1 (d13890 v h) b18 b5 b13 (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  exact u7x7 (d13889 v h) (neg2 b155) b68 (neg2 b3) b67 (neg2 b58) (neg2 b61) b2

theorem d13894 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d13887 v h) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b137 : ¬ v 137 := u3x0 h.g24.c3352 (neg2 b69) b12
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b173 : ¬ v 173 := u3x0 h.g27.c3584 (neg2 b69) b12
  have b18 : v 18 := u7x0 (d13893 v h) (neg2 b3) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b198 : v 198 := u7x1 (d13892 v h) (neg2 b18) b5 b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b14 : ¬ v 14 := u12x1 (d13888 v h) (neg2 b18) b68 (neg2 b92) (neg2 b3) b67 b127 b163 b348 (neg2 b58) (neg2 b61) (neg2 b1)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b76 : v 76 := u5x4 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b14
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b138 : ¬ v 138 := u3x0 h.g24.c3361 (neg2 b75) b22
  exact u8x8 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245 (neg2 b76)

theorem d13895 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 69 ∨ v 5 ∨ v 6 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b198 : v 198 := u7x1 (d13892 v h) (neg2 b18) b5 b6 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b50 : ¬ v 50 := u8x0 (d13781 v h) (neg2 b17) b68 (neg2 b58) (neg2 b18) b67 (neg2 b61) b66
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d13896 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b5 : ¬ v 5 := u6x0 (d13887 v h) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b69 : ¬ v 69 := u6x0 (d13894 v h) b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b18 : ¬ v 18 := u8x0 (d13895 v h) b69 b5 b6 (neg2 b11) (neg2 b58) (neg2 b61) (neg2 b1)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : v 155 := u5x1 (d13890 v h) b18 b5 b13 (neg2 b1)
  have b3 : ¬ v 3 := u7x1 (d13893 v h) b18 b6 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b10 : v 10 := u5x1 h.g10.c1084 b3 b66 b67 b68
  exact u4x4 h.g4.c346 (neg2 b4) (neg2 b10) (neg2 b58) (neg2 b61)

theorem d13897 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 5 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b155 : v 155 := u5x1 (d13890 v h) b18 b5 b13 (neg2 b1)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b68 : ¬ v 68 := u4x3 (d7878 v h) b74 b13 b5
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b3 : ¬ v 3 := u8x3 (d13804 v h) (neg2 b42) b68 (neg2 b58) b67 (neg2 b4) (neg2 b61) b66
  exact u5x5 h.g10.c1084 b3 b10 b66 b67 b68

theorem d13898 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 92 ∨ v 54 ∨ v 50 ∨ v 67 ∨ v 68 ∨ ¬ v 18 ∨ ¬ v 58 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b157 : ¬ v 157 := u3x0 h.g26.c3488 (neg2 b92) b50
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b4 : ¬ v 4 := u7x2 (d13561 v h) b68 b3 b67 (neg2 b18) (neg2 b58) b66
  have b71 : v 71 := u5x3 h.g19.c2512 b50 b69 b54 (neg2 b92)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d13899 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 5 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : ¬ v 67 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u6x0 (d13897 v h) b5 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b17 : v 17 := u5x0 h.g12.c1331 b21 b66 (neg2 b75) b68
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u8x0 (d13527 v h) b67 (neg2 b18) (neg2 b6) b68 b5 (neg2 b58) (neg2 b1)
  have b50 : ¬ v 50 := u8x0 (d13781 v h) (neg2 b17) b68 (neg2 b58) (neg2 b18) b67 (neg2 b61) b66
  have b34 : ¬ v 34 := u8x0 (d13575 v h) (neg2 b18) (neg2 b61) b68 b67 (neg2 b17) (neg2 b58) b66
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b225 : v 225 := u5x4 h.g35.c4435 b2 b34 (neg2 b158) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b49 : v 49 := u4x2 (d10029 v h) b50 (neg2 b225) b2
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b3 : v 3 := u9x0 (d13898 v h) (neg2 b92) b54 b50 b67 b68 (neg2 b18) (neg2 b58) b2
  have b155 : ¬ v 155 := u7x0 (d13889 v h) b68 (neg2 b3) b67 (neg2 b58) (neg2 b61) b2
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b41 : ¬ v 41 := u8x4 (d13327 v h) (neg2 b3) b54 b155 b22 (neg2 b6) (neg2 b11) (neg2 b1)
  have b234 : ¬ v 234 := u3x0 h.g31.c3986 (neg2 b92) b51
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u15x15 (d13278 v h) (neg2 b49) (neg2 b17) b382 b354 b326 b93 b34 b235 b127 (neg2 b45) b41 (neg2 b18) (neg2 b61) (neg2 b11) (neg2 b1)

theorem d13900 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 5 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u6x0 (d13897 v h) b5 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3740 (neg2 b67) b5
  have b332 : v 332 := u5x4 h.g51.c7025 (neg2 b67) b329 b330 b331
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b252 : v 252 := u2x1 h.g51.c7017 (neg2 b332)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b276 : ¬ v 276 := u3x0 h.g46.c6559 (neg2 b252) b13
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u3x3 h.g24.c3347 (neg2 b135) (neg2 b92) b53

theorem d13902 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 156 ∨ v 198 ∨ v 195 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d13903 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 55 ∨ v 352 ∨ ¬ v 87 ∨ ¬ v 23 ∨ v 5 ∨ ¬ v 6 ∨ v 351 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b197 : v 197 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b43 : v 43 := u3x2 h.g28.c3745 (neg2 b197) (neg2 b87)
  have b353 : v 353 := u4x3 h.g53.c7199 (neg2 b91) b351 b352
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b14 : ¬ v 14 := u4x1 h.g2.c213 (neg2 b6) (neg2 b19) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c437 (neg2 b19) (neg2 b23) (neg2 b43)
  have b252 : v 252 := u2x1 h.g53.c7191 (neg2 b353)
  have b39 : ¬ v 39 := u4x3 h.g4.c409 (neg2 b19) (neg2 b23) (neg2 b35)
  exact u5x5 h.g43.c5908 b14 b39 b47 b55 (neg2 b252)

theorem d13904 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b177 : ¬ v 177 := u2x0 (d7950 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b18 : v 18 := u6x0 (d13897 v h) b5 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b67 : ¬ v 67 := u6x0 (d13900 v h) b5 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b68 : v 68 := u7x1 (d13899 v h) b67 b5 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b74 : v 74 := u4x0 (d7878 v h) b13 b5 (neg2 b68)
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b179 : ¬ v 179 := u3x0 h.g27.c3624 (neg2 b68) b13
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b86 : ¬ v 86 := u7x1 (d13180 v h) (neg2 b68) b13 b251 (neg2 b74) b249 b2
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b50 : v 50 := u5x0 (d13902 v h) (neg2 b156) b198 b195 (neg2 b1)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b55 : ¬ v 55 := u4x3 h.g5.c460 (neg2 b18) (neg2 b23) (neg2 b50)
  have b197 : ¬ v 197 := u9x0 (d13903 v h) b55 b352 (neg2 b87) (neg2 b23) b5 (neg2 b6) b351 (neg2 b75)
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  have b51 : ¬ v 51 := u5x3 (d12736 v h) b101 (neg2 b90) (neg2 b19) (neg2 b74)
  exact u5x5 h.g20.c2643 b51 b53 (neg2 b90) b55 b76

theorem d13905 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 134 ∨ v 170 ∨ v 206 ∨ v 242 ∨ v 21 ∨ ¬ v 18 ∨ ¬ v 196 ∨ v 53 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b169 : ¬ v 169 := u3x0 h.g26.c3563 (neg2 b90) b53
  have b133 : ¬ v 133 := u3x0 h.g24.c3331 (neg2 b90) b53
  have b241 : ¬ v 241 := u3x0 h.g32.c4028 (neg2 b90) b53
  have b23 : v 23 := u4x1 (d13174 v h) (neg2 b68) b13 (neg2 b74)
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  have b51 : ¬ v 51 := u5x3 (d12736 v h) b101 (neg2 b90) (neg2 b19) (neg2 b74)
  have b55 : ¬ v 55 := u4x3 h.g5.c460 (neg2 b18) (neg2 b23) (neg2 b50)
  have b76 : ¬ v 76 := u10x0 (d12090 v h) b242 b170 b206 b134 b169 b205 b241 b133 b21
  exact u5x5 h.g20.c2643 b51 b53 (neg2 b90) b55 b76

theorem d13907 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 76 ∨ v 63 ∨ v 74 ∨ ¬ v 87 ∨ v 12 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b43 : v 43 := u5x0 h.g18.c2252 b73 b74 (neg2 b87) b76
  have b59 : v 59 := u5x0 h.g21.c2905 b73 b74 b63 b76
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b71 : v 71 := u7x1 (d12175 v h) (neg2 b59) (neg2 b43) b72 (neg2 b5) b69 (neg2 b58)
  exact u6x6 (d11220 v h) (neg2 b71) b41 b4 b122 b3 b12

theorem d13908 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 156 ∨ ¬ v 50 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b41 : v 41 := u5x2 h.g33.c4148 b3 b122 b49 b57
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u5x5 h.g17.c2189 b42 b69 b46 (neg2 b87) b72

theorem d13909 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 196 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3336 (neg2 b75) b21
  have b74 : ¬ v 74 := u13x0 (d13905 v h) b134 b170 b206 b242 b21 (neg2 b18) (neg2 b196) b53 (neg2 b50) (neg2 b68) b13 b101
  have b17 : ¬ v 17 := u7x0 (d13908 v h) (neg2 b156) (neg2 b50) b3 (neg2 b11) (neg2 b58) (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b63 : v 63 := u10x2 (d13907 v h) b73 b76 b74 (neg2 b87) b12 (neg2 b5) (neg2 b6) (neg2 b58) (neg2 b1)
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b55 : ¬ v 55 := u4x1 h.g9.c768 (neg2 b50) (neg2 b58) (neg2 b63)
  have b49 : v 49 := u5x0 h.g19.c2468 b53 b66 b67 b56
  have b51 : v 51 := u5x0 h.g19.c2591 b73 (neg2 b90) b55 b56
  exact u4x4 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49) (neg2 b51)

theorem d13910 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b196 : v 196 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b156 : ¬ v 156 := u8x0 (d13909 v h) (neg2 b196) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b43 : v 43 := u3x2 h.g28.c3737 (neg2 b196) (neg2 b86)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d13911 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 198 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b196 : ¬ v 196 := u7x0 (d13910 v h) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b106 : ¬ v 106 := u3x1 (d13133 v h) (neg2 b155) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b95 : ¬ v 95 := u7x0 (d13775 v h) b198 b196 b106 (neg2 b5) b59 (neg2 b1)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b230 : v 230 := u5x4 h.g40.c5203 b10 b122 b45 b53
  have b228 : ¬ v 228 := u2x0 h.g31.c3938 b95
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b206 : ¬ v 206 := u2x0 h.g29.c3797 b91
  have b227 : v 227 := u5x2 h.g31.c3954 (neg2 b230) b226 b228 b229
  have b9 : v 9 := u7x0 (d13588 v h) b206 b242 b172 b241 b205 (neg2 b68)
  have b94 : v 94 := u2x1 h.g31.c3930 (neg2 b227)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b326 : v 326 := u4x1 h.g50.c6992 (neg2 b94) b327 b328
  exact u2x2 (d8073 v h) (neg2 b326) b57

theorem d13912 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : ¬ v 198 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b196 : ¬ v 196 := u7x0 (d13910 v h) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b73 : ¬ v 73 := u5x0 (d13776 v h) b198 b196 (neg2 b5) (neg2 b1)
  have b155 : ¬ v 155 := u8x0 (d13911 v h) b198 (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u7x0 (d13908 v h) (neg2 b156) (neg2 b50) b3 (neg2 b11) (neg2 b58) (neg2 b1)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b49 : v 49 := u5x0 h.g19.c2468 b53 b66 b67 b56
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b55 : v 55 := u5x3 h.g19.c2600 b51 b73 b54 b56
  have b23 : ¬ v 23 := u4x1 h.g5.c460 (neg2 b18) (neg2 b50) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c768 (neg2 b50) (neg2 b55) (neg2 b58)
  have b74 : ¬ v 74 := u4x3 (d13174 v h) (neg2 b68) b23 b13
  exact u10x10 (d13907 v h) b73 b76 b63 b74 (neg2 b87) b12 (neg2 b5) (neg2 b6) (neg2 b58) (neg2 b1)

theorem d13913 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b198 : v 198 := u7x0 (d13912 v h) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u2x0 (d13595 v h) (neg2 b1)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b18 : v 18 := u3x2 h.g25.c3477 (neg2 b156) (neg2 b75)
  have b17 : ¬ v 17 := u7x0 (d13908 v h) (neg2 b156) (neg2 b50) b3 (neg2 b11) (neg2 b58) (neg2 b1)
  have b49 : v 49 := u5x0 h.g19.c2467 b53 b66 b67 (neg2 b92)
  have b21 : ¬ v 21 := u4x1 h.g5.c486 (neg2 b18) (neg2 b58) (neg2 b61)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b76 : ¬ v 76 := u5x4 h.g12.c1332 b17 b21 b66 (neg2 b75)
  have b24 : v 24 := u5x4 h.g12.c1333 b17 b21 b66 (neg2 b75)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b55 : v 55 := u5x3 h.g19.c2600 b51 b73 b54 b56
  have b23 : ¬ v 23 := u4x1 h.g5.c460 (neg2 b18) (neg2 b50) (neg2 b55)
  have b63 : ¬ v 63 := u4x3 h.g9.c768 (neg2 b50) (neg2 b55) (neg2 b58)
  have b74 : ¬ v 74 := u4x3 (d13174 v h) (neg2 b68) b23 b13
  exact u10x10 (d13907 v h) b73 b76 b63 b74 (neg2 b87) b12 (neg2 b5) (neg2 b6) (neg2 b58) (neg2 b1)

theorem d13914 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 68 ∨ v 13 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  exact u6x6 (d8401 v h) (neg2 b68) b214 b180 b250 b13 b249

theorem d13915 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b14 : v 14 := u4x0 (d13914 v h) (neg2 b68) b13 b2
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b198 : v 198 := u7x0 (d13912 v h) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b156 : ¬ v 156 := u7x0 (d13913 v h) (neg2 b50) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b74 : ¬ v 74 := u7x4 (d13180 v h) (neg2 b68) (neg2 b86) b13 b251 b249 b2
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  exact u5x5 h.g19.c2635 b51 b53 b74 b55 (neg2 b92)

theorem d13916 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 50 ∨ ¬ v 68 ∨ v 12 ∨ v 3 ∨ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b14 : v 14 := u4x0 (d13914 v h) (neg2 b68) b13 b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b54 : v 54 := u5x2 h.g19.c2517 b50 b69 b55 b72
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b39 : v 39 := u5x1 h.g43.c5808 b13 b153 b55 b225
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b4 : ¬ v 4 := u4x0 h.g3.c264 (neg2 b14) (neg2 b34) (neg2 b39)
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3480 (neg2 b91) b50
  exact u5x5 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158) b155

theorem d13917 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 50 ∨ ¬ v 68 ∨ v 12 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  exact u6x6 (d13390 v h) b230 b194 b3 b12 (neg2 b11) (neg2 b1)

theorem d13918 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 10 ∨ ¬ v 4 ∨ ¬ v 55 ∨ v 50 ∨ ¬ v 14 ∨ v 193 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b191 : ¬ v 191 := u2x0 h.g28.c3698 b90
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b64 : ¬ v 64 := u4x3 h.g4.c349 (neg2 b4) (neg2 b16) (neg2 b58)
  have b56 : ¬ v 56 := u4x3 h.g4.c336 (neg2 b14) (neg2 b16) (neg2 b55)
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b40 : v 40 := u5x1 h.g44.c6135 b15 b153 b56 b64
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b40)
  exact u5x5 h.g35.c4436 b2 b34 (neg2 b158) b50 (neg2 b230)

theorem d13919 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b213 : ¬ v 213 := u2x0 (d7957 v h) b13
  have b249 : ¬ v 249 := u2x0 (d7964 v h) b13
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b251 : ¬ v 251 := u3x0 h.g32.c4088 (neg2 b68) b13
  have b215 : ¬ v 215 := u3x0 h.g30.c3856 (neg2 b68) b13
  have b14 : v 14 := u4x0 (d13914 v h) (neg2 b68) b13 b2
  have b50 : ¬ v 50 := u6x0 (d13915 v h) (neg2 b68) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b216 : ¬ v 216 := u4x0 h.g30.c3863 b213 b214 b215
  have b331 : ¬ v 331 := u2x0 h.g51.c7009 b216
  have b55 : v 55 := u7x0 (d13916 v h) b50 (neg2 b68) b12 b3 b13 (neg2 b1)
  have b4 : v 4 := u7x0 (d13917 v h) b50 (neg2 b68) b12 b3 (neg2 b11) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b156 : ¬ v 156 := u12x0 (d13918 v h) b10 (neg2 b4) (neg2 b55) b50 (neg2 b14) b193 (neg2 b5) (neg2 b6) (neg2 b11) (neg2 b58) (neg2 b1)
  have b155 : v 155 := u5x4 (d12488 v h) b2 b156 (neg2 b68) (neg2 b158)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b74 : ¬ v 74 := u7x4 (d13180 v h) (neg2 b68) (neg2 b86) b13 b251 b249 b2
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b43 : ¬ v 43 := u4x3 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42)
  have b48 : v 48 := u5x4 h.g18.c2311 b43 b45 b74 b47
  have b250 : ¬ v 250 := u3x0 h.g32.c4085 (neg2 b86) b47
  have b16 : ¬ v 16 := u4x1 h.g3.c293 (neg2 b4) (neg2 b42) (neg2 b48)
  have b252 : ¬ v 252 := u4x0 h.g33.c4095 b249 b250 b251
  have b67 : v 67 := u5x3 h.g10.c1086 b3 b10 b66 b16
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  exact u5x5 h.g51.c7025 (neg2 b67) b329 b330 b331 b332

theorem d13920 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 50 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u5x0 (d13919 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b71 : ¬ v 71 := u5x3 h.g10.c1105 b3 b10 b12 b68
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  exact u9x9 (d13668 v h) (neg2 b41) b59 (neg2 b5) b230 (neg2 b34) (neg2 b194) (neg2 b11) (neg2 b4) (neg2 b1)

theorem d13921 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : ¬ v 68 := u5x0 (d13919 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b4 : ¬ v 4 := u6x0 (d13920 v h) b50 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b54 : v 54 := u5x2 h.g19.c2511 b50 b69 b71 b72
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b34 : v 34 := u5x1 h.g35.c4435 b2 (neg2 b158) b50 b225
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b47 : ¬ v 47 := u4x3 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : ¬ v 88 := u5x4 h.g18.c2328 b43 b45 b46 b47
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d13922 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 4 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b50 : v 50 := u5x0 (d13921 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b194 : v 194 := u6x1 (d13390 v h) b230 b3 b12 (neg2 b11) (neg2 b1)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b9 : v 9 := u5x0 h.g40.c5158 b37 b153 b53 b225
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : v 45 := u5x2 h.g40.c5203 b10 b122 b53 b230
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u6x6 (d13329 v h) b3 b10 b42 b46 b71 b2

theorem d13923 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 194 ∨ v 12 ∨ v 3 ∨ ¬ v 11 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b46 : v 46 := u5x2 h.g41.c5524 b12 b122 b194 b62
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d13924 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : v 50 := u5x0 (d13921 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  have b68 : ¬ v 68 := u5x0 (d13919 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b71 : ¬ v 71 := u6x3 (d13389 v h) b4 b3 b12 (neg2 b11) (neg2 b1)
  have b230 : v 230 := u6x0 (d13922 v h) b4 b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b332 : ¬ v 332 := u3x0 h.g51.c7019 (neg2 b230) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b9 : ¬ v 9 := u7x0 (d13923 v h) b194 b12 b3 (neg2 b11) (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b225 : v 225 := u5x4 h.g40.c5158 b9 b37 b153 b53
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b41 : v 41 := u5x2 (d10718 v h) (neg2 b225) b4 b3 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  exact u5x5 h.g15.c1816 b33 b37 b66 b67 b68

theorem d13925 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b6 : v 6 := u5x0 (d13896 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b5 : v 5 := u5x0 (d13904 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b68 : ¬ v 68 := u5x0 (d13919 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b50 : v 50 := u5x0 (d13921 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b4 : v 4 := u5x0 (d13924 v h) b13 (neg2 b58) (neg2 b61) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1105 b3 b10 b12 b68
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b63 : ¬ v 63 := u4x3 h.g4.c348 (neg2 b4) (neg2 b14) (neg2 b58)
  have b55 : ¬ v 55 := u4x3 h.g3.c320 (neg2 b4) (neg2 b14) (neg2 b50)
  have b39 : v 39 := u5x1 h.g43.c5810 b13 b153 b55 b63
  have b34 : ¬ v 34 := u4x2 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b39)
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b33 : ¬ v 33 := u4x2 h.g1.c89 (neg2 b1) (neg2 b11) (neg2 b38)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  exact u6x6 (d13390 v h) b230 b194 b3 b12 (neg2 b11) (neg2 b1)

theorem d13926 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 12 ∨ ¬ v 11 ∨ v 3 ∨ v 10 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b230 : v 230 := u6x0 (d13390 v h) b194 b3 b12 (neg2 b11) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d13923 v h) b194 b12 b3 (neg2 b11) (neg2 b61) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b46 : v 46 := u5x2 h.g41.c5523 b12 b122 b194 (neg2 b248)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b34 : ¬ v 34 := u4x0 h.g8.c682 (neg2 b37) (neg2 b58) (neg2 b61)
  have b57 : v 57 := u4x2 (d7986 v h) b3 b41 b194
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  exact u4x4 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57) (neg2 b61)

theorem d13927 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 11 ∨ v 69 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g7.c645 (neg2 b33) (neg2 b34) (neg2 b49)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d13928 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 57 ∨ ¬ v 34 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b49 : ¬ v 49 := u7x0 (d13927 v h) (neg2 b33) (neg2 b34) (neg2 b11) b69 (neg2 b13) (neg2 b1)
  have b41 : v 41 := u5x2 h.g33.c4148 b3 b122 b49 b57
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d13929 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 33 ∨ v 62 ∨ v 63 ∨ ¬ v 9 ∨ v 37 ∨ ¬ v 34 ∨ ¬ v 230 ∨ v 12 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : v 54 := u5x3 h.g41.c5530 b12 b122 b46 b62
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  have b14 : v 14 := u5x0 h.g43.c5855 b122 b47 b55 b63
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b38 : ¬ v 38 := u4x1 h.g7.c655 (neg2 b34) (neg2 b50) (neg2 b54)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g7.c657 (neg2 b34) (neg2 b50) (neg2 b56)
  exact u5x5 h.g15.c1842 b33 b37 b38 b39 b40

theorem d13930 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 12 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 4 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g4.c346 (neg2 b4) (neg2 b58) (neg2 b61)
  have b194 : v 194 := u8x0 (d13926 v h) b12 (neg2 b11) b3 b10 (neg2 b58) (neg2 b61) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b34 : v 34 := u5x1 h.g35.c4433 b2 (neg2 b158) (neg2 b194) (neg2 b230)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g2.c192 (neg2 b9) (neg2 b13) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b33 : ¬ v 33 := u7x0 (d13928 v h) b57 (neg2 b34) (neg2 b11) b3 (neg2 b13) (neg2 b1)
  have b41 : ¬ v 41 := u13x0 (d13929 v h) b33 b62 b63 (neg2 b9) b37 (neg2 b34) (neg2 b230) b12 (neg2 b11) (neg2 b4) (neg2 b13) (neg2 b1)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b68 : v 68 := u5x4 h.g17.c2147 b41 b45 b66 b47
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g1.c139 (neg2 b11) (neg2 b46) (neg2 b48)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13931 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 53 ∨ v 49 ∨ v 360 ∨ ¬ v 13 ∨ v 359 ∨ ¬ v 11 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  have b68 : v 68 := u5x4 h.g19.c2472 b49 b53 b66 b55
  have b56 : v 56 := u5x4 h.g19.c2474 b49 b53 b66 b55
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g2.c167 (neg2 b11) (neg2 b54) (neg2 b56)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13932 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 9 ∨ v 360 ∨ ¬ v 13 ∨ v 359 ∨ ¬ v 11 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b68 : v 68 := u5x4 h.g10.c1090 b3 b10 b66 b14
  have b16 : v 16 := u5x4 h.g10.c1092 b3 b10 b66 b14
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g0.c27 (neg2 b11) (neg2 b12) (neg2 b16)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13933 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b360 : ¬ v 360 := u3x0 h.g53.c7251 (neg2 b230) b2
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : ¬ v 12 := u8x0 (d13932 v h) (neg2 b9) b360 (neg2 b13) b359 (neg2 b11) b3 b2
  have b4 : ¬ v 4 := u8x4 (d13930 v h) (neg2 b230) b12 (neg2 b11) b3 (neg2 b58) (neg2 b61) (neg2 b1)
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d13934 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 9 ∨ v 360 ∨ ¬ v 13 ∨ v 359 ∨ ¬ v 11 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  exact u8x8 (d13931 v h) (neg2 b54) b53 b49 b360 (neg2 b13) b359 (neg2 b11) b2

theorem d13935 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 360 ∨ ¬ v 13 ∨ v 359 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61)
  have b12 : ¬ v 12 := u8x0 (d13932 v h) (neg2 b9) b360 (neg2 b13) b359 (neg2 b11) b3 b2
  have b54 : ¬ v 54 := u7x0 (d13934 v h) (neg2 b9) b360 (neg2 b13) b359 (neg2 b11) (neg2 b1)
  have b46 : v 46 := u5x2 h.g41.c5530 b12 b122 b54 b62
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  have b68 : v 68 := u5x4 h.g17.c2147 b41 b45 b66 b47
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g1.c139 (neg2 b11) (neg2 b46) (neg2 b48)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13936 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 360 ∨ ¬ v 58 ∨ v 359 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d13935 v h) b360 (neg2 b13) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b42 : v 42 := u7x2 (d13271 v h) b3 b9 b41 (neg2 b58) (neg2 b61) b2
  have b45 : ¬ v 45 := u4x1 h.g8.c738 (neg2 b42) (neg2 b58) (neg2 b61)
  have b68 : v 68 := u5x4 h.g17.c2147 b41 b45 b66 b47
  have b48 : v 48 := u5x4 h.g17.c2149 b41 b45 b66 b47
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b15 : ¬ v 15 := u4x1 h.g1.c139 (neg2 b11) (neg2 b46) (neg2 b48)
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  exact u2x2 (d8053 v h) (neg2 b148) b15

theorem d13937 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 14 ∨ ¬ v 12 ∨ v 9 ∨ v 360 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b357 : v 357 := u5x1 h.g53.c7257 (neg2 b68) b358 b359 b360
  have b148 : v 148 := u2x1 h.g53.c7225 (neg2 b357)
  have b15 : v 15 := u2x1 (d8053 v h) (neg2 b148)
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b10 : v 10 := u5x1 h.g10.c1092 b3 b66 b14 b16
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b156 : v 156 := u5x1 (d12488 v h) b2 (neg2 b68) (neg2 b158) b155
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b91 : v 91 := u2x1 h.g28.c3706 (neg2 b192)
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b53 : ¬ v 53 := u4x1 h.g9.c766 (neg2 b50) (neg2 b58) (neg2 b61)
  exact u5x5 h.g40.c5159 b9 b37 b153 b53 (neg2 b244)

theorem d13938 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 360 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b46 : ¬ v 46 := u8x0 (d13936 v h) b360 (neg2 b58) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d13935 v h) b360 (neg2 b13) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u7x0 (d13933 v h) (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b12 : v 12 := u5x0 h.g41.c5528 b122 b46 b54 b230
  have b14 : ¬ v 14 := u4x3 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b12)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b334 : ¬ v 334 := u2x0 h.g51.c7034 b180
  have b68 : ¬ v 68 := u11x0 (d13937 v h) b14 (neg2 b12) b9 b360 (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) b2
  have b10 : v 10 := u5x1 h.g10.c1090 b3 b66 b14 b68
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b252 : ¬ v 252 := u3x1 h.g49.c6824 (neg2 b308) b14
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b336 : ¬ v 336 := u2x0 h.g51.c7050 b252
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b53 : v 53 := u5x3 h.g40.c5159 b9 b37 b153 (neg2 b244)
  have b50 : v 50 := u5x0 h.g19.c2511 b69 b54 b71 b72
  exact u4x4 h.g9.c766 (neg2 b50) (neg2 b53) (neg2 b58) (neg2 b61)

theorem d13939 (v : Nat → Prop) (h : Inputs v) : v 360 ∨ ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b360 : ¬ v 360 := fun z => rejected (Or.inl z)
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b230 : ¬ v 230 := u7x0 (d13933 v h) (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b359 : ¬ v 359 := u3x0 h.g53.c7243 (neg2 b194) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d13935 v h) b360 (neg2 b13) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b46 : ¬ v 46 := u8x0 (d13936 v h) b360 (neg2 b58) b359 (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b54 : v 54 := u8x0 (d13938 v h) b360 (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  have b53 : v 53 := u8x1 (d13931 v h) (neg2 b54) b49 b360 (neg2 b13) b359 (neg2 b11) b2
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b225 : ¬ v 225 := u4x1 (d10029 v h) b50 b49 b2
  have b42 : v 42 := u5x0 h.g17.c2192 b69 b46 b47 b72
  have b14 : v 14 := u5x0 h.g43.c5853 b122 b47 b55 b230
  have b34 : v 34 := u5x1 h.g35.c4432 b2 (neg2 b158) (neg2 b194) b225
  have b33 : ¬ v 33 := u4x0 h.g7.c617 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : ¬ v 57 := u4x2 h.g8.c729 (neg2 b41) (neg2 b42) (neg2 b58)
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  have b37 : ¬ v 37 := u4x1 h.g8.c682 (neg2 b34) (neg2 b58) (neg2 b61)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b319 : ¬ v 319 := u3x0 h.g50.c6914 (neg2 b244) b37
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b68 : ¬ v 68 := u7x2 (d13917 v h) b4 b50 b12 b3 (neg2 b11) (neg2 b1)
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b242 : ¬ v 242 := u3x0 h.g32.c4030 (neg2 b67) b9
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  exact u3x3 h.g32.c4042 (neg2 b243) (neg2 b84) b37

theorem d13940 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 360 ∨ v 275 ∨ v 274 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b360 : v 360 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b244 : ¬ v 244 := u3x1 h.g53.c7254 (neg2 b360) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d13941 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 13 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b55 : ¬ v 55 := u4x3 h.g2.c166 (neg2 b11) (neg2 b13) (neg2 b54)
  have b53 : ¬ v 53 := u4x2 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b54)
  have b41 : v 41 := u4x3 (d7990 v h) b230 b3 b49
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b14 : v 14 := u5x0 h.g43.c5853 b122 b47 b55 b230
  have b10 : v 10 := u5x0 h.g40.c5203 b122 b45 b53 b230
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d13942 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ v 53 ∨ ¬ v 136 ∨ v 54 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 13 ∨ ¬ v 11 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : ¬ v 12 := u4x2 h.g0.c26 (neg2 b11) (neg2 b13) (neg2 b14)
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b45 : v 45 := u5x2 h.g40.c5230 b10 (neg2 b136) b53 b230
  exact u4x4 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45) (neg2 b46)

theorem d13943 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 58 ∨ ¬ v 11 ∨ v 69 ∨ ¬ v 61 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u4x0 h.g8.c738 (neg2 b45) (neg2 b58) (neg2 b61)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c136 (neg2 b9) (neg2 b13) (neg2 b45)
  exact u5x5 h.g17.c2192 b42 b69 b46 b47 b72

theorem d13944 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 136 ∨ v 45 ∨ ¬ v 9 ∨ v 230 ∨ ¬ v 13 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : ¬ v 54 := u7x0 (d13941 v h) (neg2 b9) b230 (neg2 b13) (neg2 b11) b3 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b14 : ¬ v 14 := u9x0 (d13942 v h) b53 (neg2 b136) b54 (neg2 b9) b230 (neg2 b13) (neg2 b11) b122
  have b10 : v 10 := u5x0 h.g40.c5203 b122 b45 b53 b230
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b55 : v 55 := u5x3 h.g43.c5853 b14 b122 b47 b230
  exact u4x4 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49) (neg2 b55)

theorem d13945 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 54 ∨ ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 58 ∨ v 69 ∨ ¬ v 61 ∨ v 72 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x0 h.g9.c766 (neg2 b53) (neg2 b58) (neg2 b61)
  have b55 : ¬ v 55 := u4x3 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53)
  exact u5x5 h.g19.c2517 b50 b69 b54 b55 b72

theorem d13946 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 194 ∨ ¬ v 11 ∨ v 3 ∨ ¬ v 61 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b72 : ¬ v 72 := u2x0 (d13865 v h) (neg2 b1)
  have b13 : v 13 := u4x0 (d13925 v h) (neg2 b58) (neg2 b61) (neg2 b1)
  have b230 : ¬ v 230 := u7x0 (d13933 v h) (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b360 : v 360 := u7x0 (d13939 v h) (neg2 b58) (neg2 b194) (neg2 b11) b3 (neg2 b61) (neg2 b1)
  have b256 : v 256 := u2x1 h.g53.c7249 (neg2 b360)
  have b9 : v 9 := u4x0 (d13940 v h) (neg2 b360) b275 b274
  have b54 : ¬ v 54 := u7x0 (d13941 v h) (neg2 b9) b230 (neg2 b13) (neg2 b11) b3 (neg2 b1)
  have b45 : ¬ v 45 := u8x0 (d13943 v h) (neg2 b9) (neg2 b13) (neg2 b58) (neg2 b11) b69 (neg2 b61) b72
  have b53 : ¬ v 53 := u8x0 (d13945 v h) b54 (neg2 b9) (neg2 b13) (neg2 b58) b69 (neg2 b61) b72
  have b10 : v 10 := u5x0 h.g40.c5203 b122 b45 b53 b230
  have b136 : ¬ v 136 := u9x1 (d13944 v h) b53 b45 (neg2 b9) b230 (neg2 b13) (neg2 b11) b3 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g4.c346 (neg2 b10) (neg2 b58) (neg2 b61)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b16 : v 16 := u3x2 h.g49.c6825 (neg2 b308) (neg2 b256)
  have b15 : v 15 := u3x2 h.g46.c6560 (neg2 b276) (neg2 b256)
  exact u4x4 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10) (neg2 b16)

end Cached8101.EightSquare
