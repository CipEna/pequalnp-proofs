import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup08

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10283 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b7 : v 7 := u5x0 (d10271 v h) b3 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d10279 v h) b3 b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10284 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 4 ∨ ¬ v 44 ∨ v 41 ∨ v 3 ∨ ¬ v 6 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u7x0 (d10280 v h) (neg2 b8) b33 (neg2 b44) b41 b3 b2
  exact u10x10 (d10282 v h) (neg2 b4) b225 (neg2 b8) (neg2 b34) (neg2 b44) b41 b3 (neg2 b6) b5 b2

theorem d10285 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 8 ∨ v 35 ∨ v 323 ∨ ¬ v 4 ∨ v 295 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 7 ∨ v 3 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b189 : ¬ v 189 := u4x2 (d7988 v h) (neg2 b225) b3 b41
  have b49 : v 49 := u5x3 h.g33.c4147 b3 b122 b41 (neg2 b225)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b25 : v 25 := u4x2 (d8021 v h) b168 b204 (neg2 b225)
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b240 : v 240 := u5x4 h.g38.c4826 b27 b35 b168 b204
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  exact u8x8 (d9032 v h) (neg2 b158) (neg2 b240) b52 b379 b351 b323 b50 b295

theorem d10286 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 326 ∨ v 323 ∨ ¬ v 4 ∨ v 298 ∨ v 295 ∨ ¬ v 44 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 7 ∨ v 3 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b8 : ¬ v 8 := u10x0 (d10284 v h) b33 (neg2 b34) (neg2 b4) (neg2 b44) b41 b3 (neg2 b6) b5 b2
  have b225 : ¬ v 225 := u17x0 (d10285 v h) b8 b35 b323 (neg2 b4) b295 (neg2 b17) b41 (neg2 b7) b3 b306 (neg2 b163) b5 b168 (neg2 b18) b272 (neg2 b1)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b189 : v 189 := u5x3 h.g36.c4664 b5 b35 b153 b225
  have b50 : ¬ v 50 := u4x2 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b51)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b57 : v 57 := u5x4 h.g33.c4199 b3 b33 b41 (neg2 b189)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b49 : v 49 := u4x2 (d9959 v h) b50 (neg2 b230) (neg2 b158)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b25 : v 25 := u4x3 (d8023 v h) b168 b240 (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c562 (neg2 b25) (neg2 b49) (neg2 b51)
  have b132 : v 132 := u5x1 h.g36.c4545 b26 (neg2 b158) b50 b58
  have b204 : v 204 := u5x3 h.g38.c4826 b27 b35 b168 b240
  exact u9x9 (d10226 v h) (neg2 b132) b299 b383 b327 b355 b60 b326 b298 (neg2 b204)

theorem d10287 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 86 ∨ v 42 ∨ v 41 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10288 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 34 ∨ v 41 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b225 : ¬ v 225 := u5x0 (d10287 v h) b86 b42 b41 b3
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

theorem d10289 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 8 ∨ v 34 ∨ v 323 ∨ v 295 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 7 ∨ v 3 ∨ v 306 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b49 : v 49 := u5x3 h.g33.c4147 b3 b122 b41 (neg2 b225)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b204 : ¬ v 204 := u3x1 h.g48.c6814 (neg2 b307) b8
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b25 : v 25 := u4x2 (d8021 v h) b168 b204 (neg2 b225)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b240 : v 240 := u5x4 h.g36.c4582 b26 b34 b168 b204
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  exact u8x8 (d9032 v h) (neg2 b158) (neg2 b240) b52 b379 b351 b323 b50 b295

theorem d10290 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u5x0 (d10271 v h) b3 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d10279 v h) b3 b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b9 : ¬ v 9 := u7x0 (d10225 v h) (neg2 b17) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b11 : ¬ v 11 := u5x0 (d10283 v h) b3 b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b34 : ¬ v 34 := u18x0 (d10286 v h) b326 b323 (neg2 b4) b298 b295 (neg2 b44) (neg2 b17) b41 (neg2 b7) b3 b306 (neg2 b163) b5 b168 (neg2 b18) b272 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b225 : ¬ v 225 := u14x0 (d10289 v h) b8 b34 b323 b295 (neg2 b17) b41 (neg2 b7) b3 b306 b168 (neg2 b18) b272 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b25 : v 25 := u4x3 (d8023 v h) b168 b240 (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c506 (neg2 b25) (neg2 b33) (neg2 b35)
  have b204 : v 204 := u5x3 h.g36.c4582 b26 b34 b168 b240
  have b132 : v 132 := u5x1 h.g37.c4778 b27 b168 b51 b240
  exact u9x9 (d10226 v h) (neg2 b132) b299 b383 b327 b355 b60 b326 b298 (neg2 b204)

theorem d10292 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 225 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10293 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 225 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b57 : ¬ v 57 := u4x2 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b51 : ¬ v 51 := u7x0 (d10292 v h) (neg2 b35) (neg2 b34) (neg2 b225) (neg2 b3) (neg2 b6) b2
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  exact u11x11 (d9987 v h) b28 b78 b370 b342 b344 b372 b36 b369 b341 b77 (neg2 b204)

theorem d10294 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 113 ∨ ¬ v 59 ∨ ¬ v 58 ∨ v 114 ∨ v 44 ∨ v 7 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b78 : v 78 := u8x0 (d9229 v h) b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  exact u3x3 h.g22.c3105 (neg2 b102) (neg2 b78) b26

theorem d10295 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 58 ∨ ¬ v 225 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10296 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 225 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u12x0 (d10293 v h) (neg2 b225) b153 (neg2 b20) (neg2 b8) (neg2 b204) b7 (neg2 b3) (neg2 b163) b5 (neg2 b18) b2
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b58 : v 58 := u5x4 h.g34.c4422 b2 b34 b153 b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b36 : v 36 := u5x1 h.g38.c4913 b7 b153 (neg2 b204) b60
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b27 : ¬ v 27 := u11x0 (d10294 v h) b113 (neg2 b59) (neg2 b58) b114 b44 b7 (neg2 b41) (neg2 b3) (neg2 b6) (neg2 b1)
  have b51 : ¬ v 51 := u7x0 (d10295 v h) (neg2 b59) (neg2 b58) (neg2 b225) (neg2 b3) (neg2 b6) b2
  have b240 : v 240 := u5x4 h.g37.c4787 b27 b132 (neg2 b163) b51
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d10297 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b17 : ¬ v 17 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b20)
  have b189 : v 189 := u13x0 (d10296 v h) (neg2 b225) b153 (neg2 b20) (neg2 b8) (neg2 b204) b7 (neg2 b41) (neg2 b3) (neg2 b163) b5 (neg2 b18) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d10298 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 230 ∨ v 194 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d10299 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b17 : ¬ v 17 := u4x2 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b225 : ¬ v 225 := u12x0 (d10297 v h) b153 (neg2 b20) (neg2 b8) (neg2 b204) b7 (neg2 b41) (neg2 b3) (neg2 b163) b5 (neg2 b18) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b9 : ¬ v 9 := u6x0 (d10298 v h) b230 b194 (neg2 b41) (neg2 b3) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  exact u5x5 h.g40.c5158 b9 b37 b153 b53 b225

theorem d10300 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 34 ∨ ¬ v 225 ∨ v 8 ∨ v 275 ∨ ¬ v 204 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d10301 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 225 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b44 : v 44 := u9x0 (d10300 v h) (neg2 b34) (neg2 b225) b8 b275 (neg2 b204) b235 b199 (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g5.c423 (neg2 b20) (neg2 b41) (neg2 b44)
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b57 : ¬ v 57 := u4x2 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b60)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b38 : v 38 := u5x1 h.g41.c5478 b11 b153 b189 (neg2 b248)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b33 : ¬ v 33 := u4x0 h.g7.c621 (neg2 b38) (neg2 b41) (neg2 b46)
  have b230 : v 230 := u6x1 (d10298 v h) (neg2 b9) b194 (neg2 b41) (neg2 b3) (neg2 b1)
  have b35 : v 35 := u7x0 (d10157 v h) b33 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  exact u4x4 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34) (neg2 b35)

theorem d10302 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 225 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b44 : v 44 := u9x0 (d10300 v h) (neg2 b34) (neg2 b225) b8 b275 (neg2 b204) b235 b199 (neg2 b1)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b17 : ¬ v 17 := u4x0 h.g5.c423 (neg2 b20) (neg2 b41) (neg2 b44)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b57 : ¬ v 57 := u4x2 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b11 : v 11 := u9x0 (d10301 v h) (neg2 b20) (neg2 b34) (neg2 b225) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  exact u4x4 h.g6.c496 (neg2 b20) (neg2 b22) (neg2 b60) (neg2 b62)

theorem d10303 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b11 : ¬ v 11 := u6x0 (d10250 v h) (neg2 b41) (neg2 b17) b235 b199 (neg2 b1)
  have b248 : ¬ v 248 := u7x1 (d10251 v h) (neg2 b41) (neg2 b17) b275 b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d10305 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d10306 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 225 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u6x0 (d10303 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u8x0 (d10302 v h) (neg2 b34) (neg2 b225) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d10309 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 189 ∨ ¬ v 225 ∨ v 17 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d10310 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 345 ∨ v 317 ∨ v 373 ∨ ¬ v 225 ∨ v 17 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u6x0 (d10309 v h) (neg2 b189) (neg2 b225) b17 (neg2 b163) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d10311 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 230 ∨ ¬ v 225 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : v 53 := u5x3 h.g40.c5230 b10 (neg2 b136) b45 b230
  have b21 : v 21 := u5x0 h.g40.c5305 (neg2 b136) b45 b199 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b50 : ¬ v 50 := u4x2 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b53)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10312 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 276 ∨ v 307 ∨ v 306 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d10313 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u6x0 (d10303 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : ¬ v 34 := u7x0 (d10306 v h) (neg2 b225) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b189 : ¬ v 189 := u10x0 (d10310 v h) b345 b317 b373 (neg2 b225) b17 (neg2 b3) (neg2 b6) (neg2 b163) b5
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b136 : ¬ v 136 := u7x0 (d10311 v h) b230 (neg2 b225) (neg2 b41) b235 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b11 : v 11 := u5x0 (d10312 v h) (neg2 b276) b307 b306 (neg2 b70)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b54 : v 54 := u5x3 h.g41.c5528 b12 b122 b46 b230
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b49 : ¬ v 49 := u4x2 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b54)
  have b50 : ¬ v 50 := u4x2 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b54)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10314 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : ¬ v 17 := u6x0 (d10303 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b225 : ¬ v 225 := u6x0 (d10313 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b22 : ¬ v 22 := u7x0 (d10183 v h) (neg2 b9) (neg2 b11) b127 b235 b199 (neg2 b1)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10315 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b189 : v 189 := u7x0 (d10314 v h) (neg2 b34) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : ¬ v 17 := u6x0 (d10303 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b225 : ¬ v 225 := u6x0 (d10313 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b54 : v 54 := u5x3 h.g41.c5483 b11 b38 b153 b225
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b21 : v 21 := u5x0 h.g41.c5332 b37 b45 b199 b235
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b22 : ¬ v 22 := u4x1 h.g5.c471 (neg2 b21) (neg2 b53) (neg2 b54)
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  have b368 : ¬ v 368 := u3x0 h.g54.c7321 (neg2 b248) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d10316 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : ¬ v 17 := u6x0 (d10303 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u5x2 h.g33.c4212 b17 b127 b199 b235
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b225 : ¬ v 225 := u6x0 (d10313 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b11 : v 11 := u7x0 (d10315 v h) (neg2 b34) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : v 22 := u5x0 h.g42.c5603 b127 b46 b199 b235
  have b9 : ¬ v 9 := u7x1 (d10183 v h) (neg2 b22) (neg2 b11) b127 b235 b199 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b54 : v 54 := u5x3 h.g42.c5582 b12 b38 b46 b230
  exact u4x4 h.g5.c471 (neg2 b21) (neg2 b22) (neg2 b53) (neg2 b54)

theorem d10317 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : ¬ v 225 := u6x0 (d10313 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10316 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b8 : ¬ v 8 := u6x0 (d10299 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b11 : v 11 := u5x0 (d10312 v h) (neg2 b276) b307 b306 (neg2 b70)
  exact u10x10 (d10093 v h) (neg2 b11) (neg2 b25) (neg2 b41) (neg2 b50) b240 b127 b132 b235 b199 (neg2 b1)

theorem d10318 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b225 : ¬ v 225 := u6x0 (d10313 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10316 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b276 : ¬ v 276 := u6x0 (d10317 v h) b7 (neg2 b41) b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b61 : v 61 := u5x4 h.g40.c5199 b10 b122 b45 b194
  have b21 : v 21 := u5x0 h.g40.c5278 b127 b45 b199 b235
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d10319 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 309 ∨ v 273 ∨ ¬ v 20 ∨ v 44 ∨ v 8 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b52 : ¬ v 52 := u6x0 (d10273 v h) (neg2 b225) (neg2 b20) (neg2 b7) (neg2 b18) (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b230 : v 230 := u5x4 h.g38.c4959 b8 b122 b44 b52
  have b60 : v 60 := u5x4 h.g38.c4961 b8 b122 b44 b52
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b61 : v 61 := u5x0 (d9842 v h) b57 b58 (neg2 b208) (neg2 b158)
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  exact u4x4 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60) (neg2 b61)

theorem d10320 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 292 ∨ v 273 ∨ ¬ v 20 ∨ v 11 ∨ ¬ v 7 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b4 : v 4 := u8x0 (d10276 v h) b8 b36 b11 b273 b44 b305 b2
  have b42 : ¬ v 42 := u4x3 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b41)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b225 : ¬ v 225 := u13x0 (d10319 v h) b310 b366 b338 b309 b273 (neg2 b20) b44 b8 (neg2 b7) b5 (neg2 b18) (neg2 b1)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b51)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b204 : ¬ v 204 := u5x3 h.g38.c4956 b8 b122 b44 b230
  have b194 : v 194 := u5x3 h.g38.c4953 b8 b122 b44 b230
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b321 : ¬ v 321 := u3x0 h.g50.c6928 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b293 : ¬ v 293 := u3x0 h.g47.c6696 (neg2 b194) b42
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b240 : ¬ v 240 := u10x0 (d8951 v h) b293 b321 b349 b377 b320 b348 b376 b44 b292
  exact u5x5 h.g38.c4826 b27 b35 b168 b204 b240

theorem d10321 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 34 ∨ ¬ v 20 ∨ v 44 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b52 : ¬ v 52 := u6x0 (d10273 v h) (neg2 b225) (neg2 b20) (neg2 b7) (neg2 b18) (neg2 b1)
  have b189 : ¬ v 189 := u10x0 (d10310 v h) b345 b317 b373 (neg2 b225) b17 (neg2 b3) (neg2 b6) (neg2 b163) b5
  have b230 : v 230 := u5x4 h.g38.c4959 b8 b122 b44 b52
  exact u5x5 h.g35.c4430 b2 b34 (neg2 b158) b189 (neg2 b230)

theorem d10322 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : v 7 := u5x0 (d10318 v h) (neg2 b41) b235 b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b9 : ¬ v 9 := u7x0 (d10229 v h) (neg2 b41) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x0 (d10272 v h) (neg2 b41) (neg2 b7) b235 b199 (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5034 b127 b44 b199 b235
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b34 : ¬ v 34 := u14x0 (d10320 v h) b292 b273 (neg2 b20) b11 (neg2 b7) (neg2 b41) (neg2 b3) (neg2 b163) b5 b168 (neg2 b18) b272 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b225 : ¬ v 225 := u10x0 (d10321 v h) b34 (neg2 b20) b44 (neg2 b7) (neg2 b3) (neg2 b163) b5 (neg2 b18) (neg2 b1)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b4 : v 4 := u6x3 (d10002 v h) (neg2 b230) b11 b305 b273 b2
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u5x5 h.g36.c4679 b5 b35 (neg2 b163) b51 b225

theorem d10323 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 240 ∨ ¬ v 225 ∨ ¬ v 34 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 163 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b51 : ¬ v 51 := u7x0 (d10292 v h) (neg2 b35) (neg2 b34) (neg2 b225) (neg2 b3) (neg2 b6) b2
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b26 : ¬ v 26 := u4x0 h.g6.c512 (neg2 b27) (neg2 b34) (neg2 b35)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g36.c4543 b26 b132 (neg2 b158) b50 b240

theorem d10324 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 35 ∨ ¬ v 225 ∨ v 33 ∨ ¬ v 204 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d10325 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 311 ∨ v 37 ∨ v 240 ∨ ¬ v 276 ∨ ¬ v 225 ∨ v 33 ∨ v 132 ∨ v 310 ∨ ¬ v 17 ∨ v 306 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b22 : ¬ v 22 := u9x0 (d10243 v h) b240 (neg2 b30) (neg2 b225) (neg2 b17) b132 b168 (neg2 b18) (neg2 b158)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  exact u3x3 h.g22.c3144 (neg2 b107) (neg2 b67) b5

theorem d10326 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 225 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b35 : ¬ v 35 := u10x0 (d10323 v h) b240 (neg2 b225) (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b36 : v 36 := u6x0 (d10324 v h) b35 (neg2 b225) b33 (neg2 b204) (neg2 b163)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b11 : v 11 := u15x0 (d10325 v h) b311 b37 b240 (neg2 b276) (neg2 b225) b33 b132 b310 (neg2 b17) b306 b5 b168 (neg2 b18) b2
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b40 : v 40 := u5x4 h.g15.c1836 b33 b37 b38 b67
  have b24 : ¬ v 24 := u4x1 h.g4.c405 (neg2 b18) (neg2 b34) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c638 (neg2 b36) (neg2 b40) (neg2 b44)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d10327 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 305 ∨ ¬ v 225 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 306 ∨ ¬ v 163 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b35 : v 35 := u6x1 (d10324 v h) b36 (neg2 b225) b33 (neg2 b204) (neg2 b163)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b240 : v 240 := u10x1 (d10323 v h) (neg2 b35) (neg2 b225) (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  exact u3x3 h.g48.c6822 (neg2 b308) (neg2 b240) b8

theorem d10328 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ v 309 ∨ v 337 ∨ v 365 ∨ ¬ v 204 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  exact u12x12 (d9401 v h) (neg2 b204) b368 b340 b312 b310 b366 b338 b365 b337 b309 b20 b5

theorem d10329 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 240 ∨ ¬ v 225 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 163 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b51 : ¬ v 51 := u7x0 (d10295 v h) (neg2 b59) (neg2 b58) (neg2 b225) (neg2 b3) (neg2 b6) b2
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  have b26 : ¬ v 26 := u4x0 h.g7.c596 (neg2 b27) (neg2 b58) (neg2 b59)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  exact u5x5 h.g36.c4543 b26 b132 (neg2 b158) b50 b240

theorem d10330 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 248 ∨ v 335 ∨ v 363 ∨ v 38 ∨ v 189 ∨ v 240 ∨ v 333 ∨ v 361 ∨ ¬ v 225 ∨ v 132 ∨ v 362 ∨ v 334 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : v 153 := u5x2 h.g41.c5478 b11 b38 b189 (neg2 b248)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b49 : v 49 := u3x2 (d9547 v h) (neg2 b153) (neg2 b225)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b30 : v 30 := u5x0 h.g42.c5672 b132 b168 b54 b240
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d10331 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b276 : ¬ v 276 := u7x0 (d10326 v h) (neg2 b225) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b20 : ¬ v 20 := u12x0 (d10327 v h) b305 (neg2 b225) (neg2 b34) (neg2 b204) b132 (neg2 b17) (neg2 b3) b306 (neg2 b163) (neg2 b18) b2
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b240 : ¬ v 240 := u10x0 (d10328 v h) b20 b309 b337 b365 (neg2 b204) b310 b366 b338 b5
  have b35 : ¬ v 35 := u10x0 (d10323 v h) b240 (neg2 b225) (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b36 : v 36 := u6x0 (d10324 v h) b35 (neg2 b225) b33 (neg2 b204) (neg2 b163)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b38 : ¬ v 38 := u8x0 (d10181 v h) (neg2 b36) (neg2 b44) (neg2 b34) b127 (neg2 b18) b235 b199
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b58 : ¬ v 58 := u10x0 (d10329 v h) (neg2 b59) b240 (neg2 b225) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b60 : v 60 := u9x8 (d9113 v h) (neg2 b204) b94 b299 b383 b355 b354 b382 b298
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b11 : v 11 := u17x0 (d10330 v h) (neg2 b248) b335 b363 b38 b189 b240 b333 b361 (neg2 b225) b132 b362 b334 (neg2 b3) (neg2 b163) b168 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  exact u5x5 h.g42.c5576 b12 b38 b46 b194 b230

theorem d10332 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 350 ∨ v 13 ∨ v 240 ∨ ¬ v 153 ∨ v 7 ∨ v 155 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b25 : v 25 := u5x0 h.g34.c4296 b132 (neg2 b153) (neg2 b189) b240
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b80 : v 80 := u4x0 (d7904 v h) b13 b78 b7
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3486 (neg2 b157) (neg2 b80) b26

theorem d10333 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 83 ∨ v 67 ∨ ¬ v 244 ∨ v 317 ∨ v 318 ∨ v 33 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6914 (neg2 b244) b37
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10334 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 150 ∨ ¬ v 153 ∨ v 110 ∨ v 201 ∨ v 36 ∨ ¬ v 20 ∨ v 33 ∨ ¬ v 204 ∨ v 200 ∨ v 109 ∨ v 149 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b112 : ¬ v 112 := u3x0 h.g22.c3188 (neg2 b84) b36
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b28 : v 28 := u3x2 h.g29.c3776 (neg2 b202) (neg2 b79)
  have b25 : v 25 := u3x2 h.g25.c3445 (neg2 b151) (neg2 b79)
  exact u4x4 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25) (neg2 b28)

theorem d10335 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 20 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b153 : v 153 := u5x2 h.g38.c4911 b7 b36 (neg2 b204) b225
  have b44 : v 44 := u5x2 h.g38.c4929 b7 b36 (neg2 b204) b225
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b84 : ¬ v 84 := u13x0 (d10334 v h) b150 (neg2 b153) b110 b201 b36 (neg2 b20) b33 (neg2 b204) b200 b109 b149 (neg2 b17)
  have b139 : ¬ v 139 := u2x0 h.g24.c3366 b84
  have b317 : ¬ v 317 := u3x0 h.g49.c6894 (neg2 b153) b33
  have b345 : ¬ v 345 := u3x0 h.g52.c7126 (neg2 b153) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b11 : v 11 := u5x0 (d10312 v h) (neg2 b276) b307 b306 (neg2 b70)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b350 : ¬ v 350 := u2x0 h.g52.c7166 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b189 : ¬ v 189 := u11x0 (d10332 v h) b350 b13 b240 (neg2 b153) b7 b155 (neg2 b17) b41 (neg2 b18) b2
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b37 : v 37 := u8x0 (d10333 v h) b83 b67 (neg2 b244) b317 b318 b33 b66
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b140 : ¬ v 140 := u4x0 h.g24.c3374 b137 b138 b139
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d10336 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b153 : v 153 := u5x2 h.g38.c4911 b7 b36 (neg2 b204) b225
  have b44 : v 44 := u5x2 h.g38.c4929 b7 b36 (neg2 b204) b225
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b84 : ¬ v 84 := u13x0 (d10334 v h) b150 (neg2 b153) b110 b201 b36 (neg2 b20) b33 (neg2 b204) b200 b109 b149 (neg2 b17)
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b276 : ¬ v 276 := u7x0 (d10335 v h) (neg2 b20) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  have b83 : v 83 := u2x1 h.g24.c3333 (neg2 b134)
  have b75 : ¬ v 75 := u3x1 h.g24.c3336 (neg2 b134) b21
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d10337 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 50 ∨ ¬ v 25 ∨ v 49 ∨ v 240 ∨ ¬ v 276 ∨ v 311 ∨ v 33 ∨ ¬ v 34 ∨ v 132 ∨ v 310 ∨ ¬ v 17 ∨ v 306 ∨ v 5 ∨ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d10338 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 153 ∨ ¬ v 276 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u6x0 (d10336 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b25 : v 25 := u5x0 h.g34.c4296 b132 (neg2 b153) (neg2 b189) b240
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b11 : v 11 := u16x0 (d10337 v h) (neg2 b50) (neg2 b25) b49 b240 (neg2 b276) b311 b33 (neg2 b34) b132 b310 (neg2 b17) b306 b5 b168 b2
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b350 : v 350 := u11x1 (d10332 v h) (neg2 b189) b13 b240 (neg2 b153) b7 b155 (neg2 b17) b41 (neg2 b18) b2
  exact u2x2 h.g52.c7166 (neg2 b350) b252

theorem d10339 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 35 ∨ ¬ v 276 ∨ v 311 ∨ ¬ v 44 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 19 ∨ v 4 ∨ v 41 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b71 : v 71 := u4x1 (d7862 v h) b72 b2 b11
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b44) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b58 : v 58 := u3x2 h.g26.c3489 (neg2 b157) (neg2 b96)
  have b59 : v 59 := u3x2 h.g26.c3522 (neg2 b162) (neg2 b96)
  exact u4x4 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58) (neg2 b59)

theorem d10340 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 276 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u6x0 (d10336 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b153 : v 153 := u5x2 h.g38.c4911 b7 b36 (neg2 b204) b225
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7126 (neg2 b153) b33
  have b317 : ¬ v 317 := u3x0 h.g49.c6894 (neg2 b153) b33
  have b35 : v 35 := u8x0 (d10338 v h) (neg2 b153) (neg2 b276) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b11 : v 11 := u15x0 (d10339 v h) (neg2 b35) (neg2 b276) b311 (neg2 b44) b33 (neg2 b34) (neg2 b204) b19 b4 b41 b306 (neg2 b163) b5 b2
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b347 : ¬ v 347 := u2x0 h.g52.c7141 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b37 : v 37 := u8x0 (d10333 v h) b83 b67 (neg2 b244) b317 b318 b33 b66
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b34) (neg2 b37)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b201 : ¬ v 201 := u3x0 h.g29.c3767 (neg2 b74) b20
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b139 : v 139 := u4x3 h.g24.c3374 (neg2 b140) b137 b138
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b84 : v 84 := u2x1 h.g24.c3366 (neg2 b139)
  have b152 : ¬ v 152 := u3x0 h.g25.c3454 (neg2 b84) b33
  have b203 : ¬ v 203 := u3x0 h.g29.c3785 (neg2 b84) b36
  have b151 : v 151 := u5x3 h.g25.c3457 (neg2 b153) b149 b150 b152
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b25 : v 25 := u3x2 h.g25.c3445 (neg2 b151) (neg2 b79)
  have b91 : v 91 := u2x1 h.g29.c3772 (neg2 b202)
  have b28 : v 28 := u3x2 h.g29.c3776 (neg2 b202) (neg2 b79)
  have b49 : v 49 := u3x2 h.g25.c3447 (neg2 b151) (neg2 b91)
  have b52 : v 52 := u3x2 h.g22.c3182 (neg2 b111) (neg2 b91)
  exact u4x4 h.g6.c563 (neg2 b25) (neg2 b28) (neg2 b49) (neg2 b52)

theorem d10341 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 319 ∨ v 347 ∨ v 375 ∨ v 225 ∨ v 33 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d10342 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b20 : ¬ v 20 := u6x0 (d10336 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b331 : ¬ v 331 := u3x0 h.g51.c7013 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b330 : ¬ v 330 := u3x0 h.g51.c7003 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b36 : v 36 := u7x0 (d10340 v h) (neg2 b276) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b375 : ¬ v 375 := u3x0 h.g55.c7378 (neg2 b244) b37
  have b347 : ¬ v 347 := u3x0 h.g52.c7146 (neg2 b244) b37
  have b319 : ¬ v 319 := u3x0 h.g50.c6914 (neg2 b244) b37
  have b35 : v 35 := u8x0 (d10341 v h) b319 b347 b375 b225 b33 (neg2 b163) b5
  have b11 : v 11 := u15x0 (d10339 v h) (neg2 b35) (neg2 b276) b311 (neg2 b44) b33 (neg2 b34) (neg2 b204) b19 b4 b41 b306 (neg2 b163) b5 b2
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b332 : ¬ v 332 := u2x0 h.g51.c7017 b252
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b24 : ¬ v 24 := u4x1 h.g4.c405 (neg2 b18) (neg2 b34) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g7.c638 (neg2 b36) (neg2 b40) (neg2 b44)
  exact u5x5 h.g44.c6253 b24 b127 b48 b199 b235

theorem d10343 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 110 ∨ v 7 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b107 : ¬ v 107 := u3x0 h.g22.c3144 (neg2 b67) b5
  have b111 : ¬ v 111 := u3x0 h.g22.c3177 (neg2 b67) b7
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d10344 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 240 ∨ v 133 ∨ ¬ v 136 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 17 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b135 : ¬ v 135 := u2x0 h.g24.c3341 b84
  have b79 : v 79 := u4x0 (d7899 v h) b78 (neg2 b68) b7
  have b134 : v 134 := u4x2 h.g24.c3349 (neg2 b136) b133 b135
  exact u3x3 h.g24.c3337 (neg2 b134) (neg2 b79) b29

theorem d10345 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 35 ∨ v 240 ∨ ¬ v 34 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 163 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10346 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b225 : ¬ v 225 := u6x0 (d10331 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d10336 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u6x0 (d10342 v h) (neg2 b34) b7 b235 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b240 : ¬ v 240 := u10x0 (d10328 v h) b20 b309 b337 b365 (neg2 b204) b310 b366 b338 b5
  have b25 : ¬ v 25 := u11x0 (d10344 v h) b240 b133 (neg2 b136) (neg2 b34) b7 (neg2 b17) b5 b168 (neg2 b18) (neg2 b1)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b49 : ¬ v 49 := u11x0 (d10345 v h) (neg2 b35) b240 (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) (neg2 b18) (neg2 b158)
  exact u4x4 (d8026 v h) b168 b240 b25 b49

theorem d10347 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 307 ∨ v 8 ∨ v 275 ∨ v 7 ∨ ¬ v 3 ∨ v 306 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b10 : v 10 := u3x2 h.g48.c6799 (neg2 b305) (neg2 b136)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  exact u4x4 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3) (neg2 b10)

theorem d10348 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 35 ∨ v 240 ∨ ¬ v 225 ∨ v 34 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  exact u10x10 (d10329 v h) (neg2 b58) (neg2 b59) b240 (neg2 b225) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2

theorem d10349 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 225 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b86 : v 86 := u4x1 h.g17.c2086 b85 b87 b88
  exact u4x4 (d7745 v h) b41 b322 (neg2 b86) (neg2 b189)

theorem d10350 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 225 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 306 ∨ ¬ v 163 ∨ ¬ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u8x0 (d10347 v h) b307 b8 b275 b7 (neg2 b3) b306 (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b59 : ¬ v 59 := u10x1 (d10329 v h) (neg2 b58) b240 (neg2 b225) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  exact u6x6 (d10187 v h) b57 b94 b383 b355 b60 (neg2 b204)

theorem d10351 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 20 ∨ ¬ v 204 ∨ v 7 ∨ v 310 ∨ v 366 ∨ v 338 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  exact u10x10 (d10328 v h) (neg2 b240) b20 b309 b337 b365 (neg2 b204) b310 b366 b338 b5

theorem d10352 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 33 ∨ ¬ v 225 ∨ v 345 ∨ v 317 ∨ v 373 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d10354 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 71 ∨ v 38 ∨ v 67 ∨ v 33 ∨ v 34 ∨ v 4 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b72 : v 72 := u5x4 h.g16.c1915 b34 b37 b38 b71
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u3x3 h.g25.c3479 (neg2 b156) (neg2 b83) b34

theorem d10355 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 67 ∨ ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 44 ∨ v 57 ∨ v 41 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b48 : v 48 := u5x4 h.g17.c2143 b41 b45 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  exact u4x4 h.g8.c750 (neg2 b44) (neg2 b48) (neg2 b60) (neg2 b64)

theorem d10356 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b20 : ¬ v 20 := u11x0 (d10350 v h) (neg2 b58) (neg2 b225) (neg2 b204) b7 (neg2 b17) (neg2 b3) b306 (neg2 b163) (neg2 b18) (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b240 : ¬ v 240 := u10x0 (d10351 v h) b20 (neg2 b204) b7 b310 b366 b338 (neg2 b17) b5 (neg2 b1)
  have b35 : v 35 := u12x1 (d10348 v h) b189 b240 (neg2 b225) b34 b132 (neg2 b17) (neg2 b3) (neg2 b163) b5 (neg2 b18) b2
  have b59 : ¬ v 59 := u10x1 (d10329 v h) (neg2 b58) b240 (neg2 b225) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b36 : v 36 := u7x0 (d10352 v h) b33 (neg2 b225) b345 b317 b373 (neg2 b204)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b37 : ¬ v 37 := u8x0 (d10355 v h) b67 (neg2 b36) (neg2 b60) (neg2 b44) b57 b41 b66
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d10357 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 150 ∨ v 33 ∨ v 201 ∨ ¬ v 20 ∨ v 35 ∨ v 110 ∨ v 225 ∨ v 82 ∨ ¬ v 204 ∨ v 7 ∨ v 149 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b150 : ¬ v 150 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b201 : ¬ v 201 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b149 : ¬ v 149 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b153 : v 153 := u5x2 h.g38.c4911 b7 b36 (neg2 b204) b225
  have b84 : ¬ v 84 := u13x0 (d10334 v h) b150 (neg2 b153) b110 b201 b36 (neg2 b20) b33 (neg2 b204) b200 b109 b149 (neg2 b17)
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  exact u2x2 (d7536 v h) (neg2 b112) b107

theorem d10358 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 230 ∨ v 240 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u5x0 (d10356 v h) b7 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b13 : ¬ v 13 := u7x2 (d8187 v h) (neg2 b17) (neg2 b11) (neg2 b1) b199 b235 b127
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b68 : ¬ v 68 := u4x3 (d7905 v h) b78 b13 b7
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b53) (neg2 b54)

theorem d10359 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 20 ∨ v 35 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u8x0 (d10347 v h) b307 b8 b275 b7 (neg2 b3) b306 (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u5x0 (d10356 v h) b7 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b149 : ¬ v 149 := u2x0 h.g25.c3425 b85
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b150 : ¬ v 150 := u2x0 h.g25.c3433 b86
  have b36 : v 36 := u13x0 (d10357 v h) b150 b33 b201 (neg2 b20) b35 b110 b225 b82 (neg2 b204) b7 b149 (neg2 b17)
  have b11 : ¬ v 11 := u7x0 (d10358 v h) b230 b240 b7 b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b37 : ¬ v 37 := u4x1 h.g7.c635 (neg2 b36) (neg2 b44) (neg2 b45)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b68 : v 68 := u5x4 h.g15.c1816 b33 b37 b66 b67
  exact u5x5 (d8301 v h) b11 b22 b209 (neg2 b68) b5

theorem d10360 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 35 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b225 : ¬ v 225 := u5x0 (d10356 v h) b7 b235 b199 (neg2 b1)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b240 : ¬ v 240 := u8x0 (d10347 v h) b307 b8 b275 b7 (neg2 b3) b306 (neg2 b1)
  have b33 : v 33 := u7x0 (d10359 v h) (neg2 b20) b35 b7 b235 b199 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b44 : v 44 := u5x2 h.g38.c4929 b7 b36 (neg2 b204) b225
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b230 : ¬ v 230 := u9x4 (d10215 v h) b42 b349 b377 b293 b348 b376 b292 (neg2 b102)
  have b11 : ¬ v 11 := u7x0 (d10358 v h) b230 b240 b7 b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b54 : ¬ v 54 := u4x3 h.g3.c324 (neg2 b6) (neg2 b12) (neg2 b51)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d10361 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 11 ∨ v 240 ∨ v 311 ∨ v 20 ∨ v 67 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 50 ∨ ¬ v 189 ∨ v 132 ∨ v 19 ∨ ¬ v 17 ∨ v 41 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b322 : ¬ v 322 := u2x0 h.g50.c6934 b248
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b86 : ¬ v 86 := u4x2 (d7745 v h) b41 b322 (neg2 b189)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b21 : ¬ v 21 := u4x1 h.g5.c458 (neg2 b18) (neg2 b50) (neg2 b53)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b80 : v 80 := u5x4 h.g13.c1511 b20 b21 b22 (neg2 b75)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u3x3 h.g26.c3519 (neg2 b162) (neg2 b80) b27

theorem d10362 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 160 ∨ v 361 ∨ v 333 ∨ v 21 ∨ v 11 ∨ v 240 ∨ v 311 ∨ v 20 ∨ ¬ v 25 ∨ v 132 ∨ v 362 ∨ v 334 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 163 ∨ v 159 ∨ v 105 ∨ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b248 : ¬ v 248 := u10x3 (d9934 v h) b12 b335 b363 b11 b362 b334 b361 b333 b2
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b80 : v 80 := u5x4 h.g13.c1511 b20 b21 b22 (neg2 b75)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u3x3 h.g26.c3519 (neg2 b162) (neg2 b80) b27

theorem d10364 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 248 ∨ v 365 ∨ v 337 ∨ v 11 ∨ v 367 ∨ v 339 ∨ v 366 ∨ v 338 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  have b368 : ¬ v 368 := u3x0 h.g54.c7321 (neg2 b248) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d10365 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 240 ∨ ¬ v 25 ∨ ¬ v 50 ∨ v 132 ∨ ¬ v 17 ∨ v 168 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b54 : ¬ v 54 := u4x3 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b50)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d10366 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 176 ∨ v 240 ∨ v 367 ∨ v 311 ∨ v 339 ∨ v 20 ∨ ¬ v 51 ∨ v 67 ∨ ¬ v 25 ∨ ¬ v 50 ∨ ¬ v 189 ∨ v 275 ∨ v 132 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 3 ∨ v 306 ∨ ¬ v 163 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u20x0 (d10361 v h) b11 b240 b311 b20 b67 b27 (neg2 b25) (neg2 b50) (neg2 b189) b132 b19 (neg2 b17) b41 b306 (neg2 b163) b5 b168 (neg2 b18) b2
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b42 : ¬ v 42 := u4x0 h.g8.c710 (neg2 b45) (neg2 b50) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g5.c458 (neg2 b18) (neg2 b50) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b248 : ¬ v 248 := u10x1 (d10364 v h) b22 b365 b337 b11 b367 b339 b366 b338 b5
  have b212 : ¬ v 212 := u20x0 (d10362 v h) b160 b361 b333 b21 b11 b240 b311 b20 (neg2 b25) b132 b362 b334 (neg2 b17) (neg2 b3) (neg2 b163) b159 b105 b168 b2
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d10367 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b225 : ¬ v 225 := u5x0 (d10356 v h) b7 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b20 : ¬ v 20 := u6x0 (d10360 v h) b35 b7 b235 b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b240 : ¬ v 240 := u10x0 (d10351 v h) b20 (neg2 b204) b7 b310 b366 b338 (neg2 b17) b5 (neg2 b1)
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b176 : ¬ v 176 := u5x2 h.g42.c5594 b22 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b11 : v 11 := u23x0 (d10366 v h) b176 b240 b367 b311 b339 b20 (neg2 b51) b67 (neg2 b25) (neg2 b50) (neg2 b189) b275 b132 (neg2 b17) b41 (neg2 b3) b306 (neg2 b163) b5 b168 (neg2 b18) b2
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b230 : v 230 := u7x1 (d10358 v h) (neg2 b11) b240 b7 b235 b199 (neg2 b1)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  exact u4x4 h.g8.c711 (neg2 b42) (neg2 b46) (neg2 b50) (neg2 b54)

theorem d10368 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u5x0 (d10346 v h) b7 b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b225 : ¬ v 225 := u5x0 (d10356 v h) b7 b235 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b35 : v 35 := u5x0 (d10367 v h) b7 b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b11 : ¬ v 11 := u7x0 (d10358 v h) b230 b240 b7 b235 b199 (neg2 b1)
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : v 53 := u5x1 h.g19.c2466 b49 b66 b67 b68
  exact u4x4 h.g7.c659 (neg2 b35) (neg2 b37) (neg2 b51) (neg2 b53)

theorem d10369 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b240 : v 240 := u5x0 (d10368 v h) b7 b235 b199 (neg2 b1)
  have b20 : v 20 := u10x1 (d10351 v h) (neg2 b240) (neg2 b204) b7 b310 b366 b338 (neg2 b17) b5 (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  exact u8x8 (d10347 v h) (neg2 b240) b307 b8 b275 b7 (neg2 b3) b306 (neg2 b1)

theorem d10370 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 67 ∨ ¬ v 212 ∨ v 11 ∨ ¬ v 244 ∨ v 240 ∨ v 33 ∨ v 361 ∨ v 333 ∨ v 204 ∨ v 362 ∨ v 334 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4826 b27 b168 b204 b240
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b30 : v 30 := u5x0 h.g42.c5720 b38 b168 b204 b240
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d10371 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 240 ∨ ¬ v 34 ∨ ¬ v 25 ∨ v 204 ∨ ¬ v 17 ∨ v 168 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u5x5 h.g42.c5720 b30 b38 b168 b204 b240

theorem d10372 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 276 ∨ v 22 ∨ v 240 ∨ v 33 ∨ v 361 ∨ v 333 ∨ v 204 ∨ v 4 ∨ v 41 ∨ ¬ v 3 ∨ v 306 ∨ v 5 ∨ v 168 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b67 : v 67 := u19x1 (d10370 v h) b22 (neg2 b212) b11 (neg2 b244) b240 b33 b361 b333 b204 b362 b334 b41 (neg2 b3) b5 b168 b235 b199 b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b72 : v 72 := u4x0 (d7865 v h) (neg2 b67) b11 b2
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3484 (neg2 b157) (neg2 b72) b4

theorem d10373 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 248 ∨ ¬ v 208 ∨ v 11 ∨ v 22 ∨ v 365 ∨ v 337 ∨ v 366 ∨ v 338 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  exact u10x10 (d10364 v h) b22 (neg2 b248) b365 b337 b11 b367 b339 b366 b338 b5

theorem d10374 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 34 ∨ v 365 ∨ v 337 ∨ v 361 ∨ v 333 ∨ v 204 ∨ v 273 ∨ ¬ v 44 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b22 : ¬ v 22 := u8x0 (d10371 v h) b240 (neg2 b34) (neg2 b25) b204 (neg2 b17) b168 (neg2 b18)
  have b176 : ¬ v 176 := u5x2 h.g42.c5594 b22 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b11 : ¬ v 11 := u4x1 h.g1.c132 (neg2 b7) (neg2 b44) (neg2 b46)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u17x1 (d10372 v h) b11 b22 b240 b33 b361 b333 b204 b4 b41 (neg2 b3) b306 b5 b168 b235 b199 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b21 : v 21 := u10x0 (d10373 v h) (neg2 b248) (neg2 b208) b11 b22 b365 b337 b366 b338 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  exact u5x5 h.g41.c5395 b29 b37 b168 b204 b240

theorem d10375 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 212 ∨ v 368 ∨ v 340 ∨ v 364 ∨ v 336 ∨ v 365 ∨ v 337 ∨ v 361 ∨ v 333 ∨ v 366 ∨ v 338 ∨ v 362 ∨ v 334 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d10376 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b7 : v 7 := u4x0 (d10369 v h) b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d10377 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 365 ∨ v 337 ∨ v 361 ∨ v 333 ∨ v 204 ∨ v 273 ∨ ¬ v 44 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : v 34 := u5x1 h.g36.c4591 b26 (neg2 b158) b204 b240
  exact u18x18 (d10374 v h) b240 (neg2 b34) b365 b337 b361 b333 b204 b273 (neg2 b44) (neg2 b7) b41 (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2

theorem d10378 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 11 ∨ v 273 ∨ v 20 ∨ v 8 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b333 : ¬ v 333 := u3x0 h.g51.c7030 (neg2 b132) b8
  have b361 : ¬ v 361 := u3x0 h.g53.c7262 (neg2 b132) b8
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b240 : v 240 := u17x0 (d10377 v h) b365 b337 b361 b333 b204 b273 (neg2 b44) (neg2 b7) b41 (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : ¬ v 212 := u18x1 (d10375 v h) b11 b368 b340 b364 b336 b365 b337 b361 b333 b366 b338 b362 b334 (neg2 b17) (neg2 b3) b5 b2
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d10379 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 34 ∨ v 132 ∨ v 318 ∨ ¬ v 208 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 127 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b35 : ¬ v 35 := u10x0 (d10323 v h) b240 (neg2 b225) (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b36 : v 36 := u6x0 (d10324 v h) b35 (neg2 b225) b33 (neg2 b204) (neg2 b163)
  have b37 : ¬ v 37 := u7x0 (d10259 v h) (neg2 b36) (neg2 b34) b127 (neg2 b18) b235 b199
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d10380 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 68 ∨ ¬ v 46 ∨ v 225 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 132 ∨ v 240 ∨ v 194 ∨ v 230 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b51 : v 51 := u5x3 h.g36.c4679 b5 b35 (neg2 b163) b225
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b30 : ¬ v 30 := u4x1 h.g6.c555 (neg2 b29) (neg2 b45) (neg2 b46)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b53 : ¬ v 53 := u4x2 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b54)
  have b55 : v 55 := u5x3 h.g19.c2472 b49 b53 b66 b68
  have b39 : ¬ v 39 := u4x1 h.g7.c656 (neg2 b34) (neg2 b50) (neg2 b55)
  have b23 : ¬ v 23 := u4x1 h.g5.c460 (neg2 b18) (neg2 b50) (neg2 b55)
  have b47 : ¬ v 47 := u4x1 h.g8.c726 (neg2 b46) (neg2 b54) (neg2 b55)
  exact u5x5 h.g43.c5982 b23 b39 b47 b199 b235

theorem d10381 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 34 ∨ v 132 ∨ v 240 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 163 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : ¬ v 49 := u11x0 (d10345 v h) (neg2 b35) b240 (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) (neg2 b18) (neg2 b158)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  exact u4x4 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d10382 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 132 ∨ v 318 ∨ ¬ v 208 ∨ v 240 ∨ v 194 ∨ v 230 ∨ ¬ v 204 ∨ v 11 ∨ ¬ v 17 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b29 : v 29 := u5x0 h.g41.c5344 b132 b168 (neg2 b208) b240
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : ¬ v 225 := u14x0 (d10379 v h) (neg2 b34) b132 b318 (neg2 b208) b240 (neg2 b204) (neg2 b17) (neg2 b3) b127 (neg2 b18) b235 b199 b2
  have b35 : ¬ v 35 := u11x0 (d10381 v h) (neg2 b34) b132 b240 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) b168 (neg2 b18) (neg2 b158)
  have b189 : v 189 := u5x3 h.g36.c4673 b5 b35 (neg2 b163) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  exact u18x18 (d10380 v h) b35 b68 (neg2 b46) b225 (neg2 b34) (neg2 b29) b132 b240 b194 b230 (neg2 b17) (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2

theorem d10383 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 60 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 58 ∨ v 189 ∨ ¬ v 225 ∨ v 34 ∨ ¬ v 29 ∨ v 132 ∨ v 240 ∨ ¬ v 248 ∨ v 11 ∨ ¬ v 44 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 6 ∨ v 5 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b42 : ¬ v 42 := u4x0 h.g8.c737 (neg2 b44) (neg2 b58) (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b38 : ¬ v 38 := u4x1 h.g7.c636 (neg2 b36) (neg2 b44) (neg2 b46)
  have b153 : v 153 := u5x2 h.g41.c5478 b11 b38 b189 (neg2 b248)
  have b49 : v 49 := u3x2 (d9547 v h) (neg2 b153) (neg2 b225)
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b37 : ¬ v 37 := u4x3 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35)
  have b61 : ¬ v 61 := u4x3 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58)
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b63 : v 63 := u5x3 h.g20.c2797 b57 b61 b66 b68
  exact u4x4 h.g8.c693 (neg2 b36) (neg2 b39) (neg2 b60) (neg2 b63)

theorem d10384 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 34 ∨ ¬ v 29 ∨ v 132 ∨ v 240 ∨ ¬ v 248 ∨ ¬ v 204 ∨ v 11 ∨ v 298 ∨ ¬ v 44 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b35 : v 35 := u12x1 (d10348 v h) b189 b240 (neg2 b225) b34 b132 (neg2 b17) (neg2 b3) (neg2 b163) b5 (neg2 b18) b2
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b59 : ¬ v 59 := u10x1 (d10329 v h) (neg2 b58) b240 (neg2 b225) b132 (neg2 b17) (neg2 b3) (neg2 b163) (neg2 b18) b2
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b36 : v 36 := u7x0 (d10352 v h) b33 (neg2 b225) b345 b317 b373 (neg2 b204)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b22 : v 22 := u22x0 (d10383 v h) (neg2 b60) (neg2 b36) (neg2 b35) (neg2 b58) b189 (neg2 b225) b34 (neg2 b29) b132 b240 (neg2 b248) b11 (neg2 b44) (neg2 b17) (neg2 b3) (neg2 b6) b5 (neg2 b18) b235 b199 b66
  have b30 : ¬ v 30 := u9x2 (d10243 v h) (neg2 b22) b240 (neg2 b225) (neg2 b17) b132 b168 (neg2 b18) (neg2 b158)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b50 : ¬ v 50 := u4x2 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b54)
  have b49 : ¬ v 49 := u4x2 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b54)
  exact u4x4 (d10029 v h) b50 (neg2 b225) b49 b2

theorem d10385 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 318 ∨ ¬ v 208 ∨ v 240 ∨ ¬ v 248 ∨ v 194 ∨ v 230 ∨ ¬ v 204 ∨ v 11 ∨ v 298 ∨ ¬ v 44 ∨ v 41 ∨ ¬ v 3 ∨ v 5 ∨ v 168 ∨ ¬ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b29 : v 29 := u5x0 h.g41.c5344 b132 b168 (neg2 b208) b240
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b34 : ¬ v 34 := u17x0 (d10382 v h) b132 b318 (neg2 b208) b240 b194 b230 (neg2 b204) b11 (neg2 b17) (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2
  have b225 : ¬ v 225 := u18x0 (d10384 v h) b34 (neg2 b29) b132 b240 (neg2 b248) (neg2 b204) b11 b298 (neg2 b44) b41 (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b30 : ¬ v 30 := u4x1 h.g6.c555 (neg2 b29) (neg2 b45) (neg2 b46)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b53 : ¬ v 53 := u4x2 h.g8.c723 (neg2 b45) (neg2 b46) (neg2 b54)
  have b55 : v 55 := u5x3 h.g19.c2472 b49 b53 b66 b68
  have b23 : ¬ v 23 := u4x1 h.g5.c460 (neg2 b18) (neg2 b50) (neg2 b55)
  have b47 : ¬ v 47 := u4x1 h.g8.c726 (neg2 b46) (neg2 b54) (neg2 b55)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d10386 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u4x0 (d10012 v h) b235 b199 (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d10134 v h) b235 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10240 v h) b235 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b3 : v 3 := u4x0 (d10290 v h) b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10322 v h) b235 b199 (neg2 b1)
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b7 : v 7 := u4x0 (d10369 v h) b235 b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b9 : ¬ v 9 := u7x0 (d10225 v h) (neg2 b17) b127 (neg2 b7) b235 b199 (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b11 : ¬ v 11 := u4x0 (d10376 v h) b235 b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b204 : v 204 := u14x0 (d10378 v h) b11 b273 b20 b8 (neg2 b7) b41 (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b132 : v 132 := u19x0 (d10385 v h) b318 (neg2 b208) b240 (neg2 b248) b194 b230 (neg2 b204) b11 b298 (neg2 b44) b41 (neg2 b3) b5 b168 (neg2 b18) b235 b199 b2
  have b333 : ¬ v 333 := u3x0 h.g51.c7030 (neg2 b132) b8
  have b361 : ¬ v 361 := u3x0 h.g53.c7262 (neg2 b132) b8
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b22 : v 22 := u10x0 (d10364 v h) (neg2 b248) b365 b337 b11 b367 b339 b366 b338 b5
  exact u4x4 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d10388 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 4 ∨ v 41 ∨ v 306 ∨ ¬ v 43 ∨ v 292 ∨ v 3 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  have b6 : v 6 := u3x2 h.g48.c6821 (neg2 b308) (neg2 b235)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b42) (neg2 b43)

theorem d10389 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 189 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 127 ∨ ¬ v 168 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b60 : v 60 := u5x4 h.g38.c4919 b7 b36 (neg2 b168) b189
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b58 : ¬ v 58 := u4x2 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b57 : v 57 := u4x2 (d9143 v h) b58 (neg2 b194) (neg2 b158)
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10390 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 292 ∨ v 273 ∨ v 365 ∨ v 337 ∨ v 281 ∨ v 18 ∨ v 204 ∨ v 368 ∨ v 340 ∨ v 284 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b43 : v 43 := u7x2 (d10055 v h) b204 (neg2 b127) b240 (neg2 b5) b132 (neg2 b1)
  have b27 : ¬ v 27 := u6x1 (d10049 v h) b204 b240 (neg2 b5) b132 (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b163 : ¬ v 163 := u5x2 h.g37.c4782 b27 b132 b204 (neg2 b235)
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b189 : ¬ v 189 := u9x0 (d10388 v h) (neg2 b4) b41 b306 (neg2 b43) b292 b3 (neg2 b235) b2
  have b36 : v 36 := u10x0 (d10389 v h) b189 (neg2 b4) b41 (neg2 b127) (neg2 b168) (neg2 b5) b3 b7 (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b36)
  have b230 : ¬ v 230 := u5x4 h.g35.c4502 b18 b34 b163 b199
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b6 : ¬ v 6 := u4x1 h.g3.c288 (neg2 b4) (neg2 b42) (neg2 b43)
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g10.c1120 b6 b73 (neg2 b70) b75 b76

theorem d10391 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 34 ∨ ¬ v 36 ∨ v 316 ∨ v 189 ∨ v 314 ∨ v 306 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 275 ∨ ¬ v 270 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b38 : v 38 := u5x1 h.g41.c5478 b11 b153 b189 (neg2 b248)
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b46 : v 46 := u9x0 (d9913 v h) b189 (neg2 b248) b194 b11 (neg2 b36) b225 (neg2 b8) b122
  have b44 : v 44 := u8x0 (d9150 v h) b11 b78 b30 (neg2 b41) b77 b7 (neg2 b1)
  exact u4x4 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44) (neg2 b46)

theorem d10392 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 41 ∨ v 194 ∨ ¬ v 265 ∨ v 18 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b248 : ¬ v 248 := u5x4 h.g41.c5523 b12 b122 b46 b194
  have b140 : ¬ v 140 := u3x1 h.g45.c6468 (neg2 b265) b22
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  exact u12x12 (d10009 v h) (neg2 b230) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18

theorem d10393 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 240 ∨ ¬ v 265 ∨ v 18 ∨ ¬ v 270 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  have b27 : v 27 := u5x0 h.g37.c4791 b132 b43 b204 (neg2 b235)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b11 : ¬ v 11 := u9x0 (d10392 v h) (neg2 b6) (neg2 b41) b194 (neg2 b265) b18 (neg2 b5) (neg2 b17) (neg2 b1)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b34 : ¬ v 34 := u15x1 (d10391 v h) b11 (neg2 b36) b316 b189 b314 b306 (neg2 b27) (neg2 b41) (neg2 b275) (neg2 b270) (neg2 b5) b3 b7 (neg2 b1)
  exact u14x14 (d10033 v h) (neg2 b275) b11 b25 b306 (neg2 b27) (neg2 b26) b34 (neg2 b127) b43 b230 b3 b7 (neg2 b168) b2

theorem d10394 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 240 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 153 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : ¬ v 28 := u4x3 h.g2.c233 (neg2 b4) (neg2 b8) (neg2 b26)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b25 : v 25 := u6x1 (d10074 v h) (neg2 b189) b28 (neg2 b240) b7 (neg2 b168)
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d10395 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b240 : v 240 := u16x0 (d10390 v h) b292 b273 b365 b337 b281 b18 b204 b368 b340 b284 (neg2 b5) b3 b7 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b41 : ¬ v 41 := u12x0 (d10393 v h) (neg2 b240) (neg2 b265) b18 (neg2 b270) b204 (neg2 b5) b3 b7 (neg2 b17) (neg2 b235) (neg2 b1)
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b34 : v 34 := u5x1 h.g35.c4511 b18 (neg2 b158) b199 (neg2 b230)
  have b4 : ¬ v 4 := u8x0 (d10394 v h) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) (neg2 b168) b153 b7
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  exact u12x12 (d10009 v h) (neg2 b230) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18

theorem d10396 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 18 ∨ v 204 ∨ ¬ v 5 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b41 : v 41 := u7x2 (d10060 v h) b204 (neg2 b17) b240 b132 (neg2 b18) (neg2 b158)
  have b27 : ¬ v 27 := u6x1 (d10049 v h) b204 b240 (neg2 b5) b132 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  exact u5x5 h.g37.c4791 b27 b132 b43 b204 (neg2 b235)

theorem d10397 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ v 11 ∨ ¬ v 34 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 240 ∨ v 25 ∨ ¬ v 270 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u8x0 (d10394 v h) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) (neg2 b168) b153 b7
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b6 : v 6 := u5x0 h.g37.c4763 b35 b43 b194 b230
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  have b36 : ¬ v 36 := u15x2 (d10391 v h) b11 (neg2 b34) b316 b189 b314 b306 (neg2 b27) (neg2 b41) (neg2 b275) (neg2 b270) (neg2 b5) b3 b7 (neg2 b1)
  exact u5x5 h.g38.c4918 b7 b36 (neg2 b168) b189 (neg2 b240)

theorem d10398 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 240 ∨ ¬ v 18 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b61 : v 61 := u5x4 h.g40.c5307 b21 (neg2 b136) b45 b199
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b189 : ¬ v 189 := u6x1 (d9847 v h) b57 (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  exact u5x5 h.g38.c4927 b7 b36 b44 b189 (neg2 b240)

theorem d10399 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 41 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4791 b132 b43 b204 (neg2 b235)
  have b18 : v 18 := u8x0 (d10395 v h) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u8x0 (d10396 v h) (neg2 b18) b204 (neg2 b5) b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b4 : ¬ v 4 := u8x0 (d10394 v h) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) (neg2 b168) b153 b7
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b136 : ¬ v 136 := u10x0 (d10398 v h) (neg2 b34) (neg2 b41) (neg2 b240) (neg2 b18) (neg2 b168) b7 (neg2 b17) b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b11 : v 11 := u12x1 (d10397 v h) b273 (neg2 b34) (neg2 b27) (neg2 b41) (neg2 b240) b25 (neg2 b270) (neg2 b5) b3 b7 (neg2 b1)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  have b248 : ¬ v 248 := u5x4 h.g42.c5685 b30 b132 b46 b204
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b371 : ¬ v 371 := u3x0 h.g54.c7346 (neg2 b212) b30
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b315 : v 315 := u10x7 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 (neg2 b240) b7
  exact u3x3 h.g49.c6881 (neg2 b315) (neg2 b208) b29

theorem d10400 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 11 ∨ v 34 ∨ ¬ v 27 ∨ v 43 ∨ ¬ v 240 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 3 ∨ v 7 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10401 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 41 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u9x0 (d10399 v h) (neg2 b41) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b18 : v 18 := u8x0 (d10395 v h) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b61 : v 61 := u5x4 h.g40.c5307 b21 (neg2 b136) b45 b199
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : v 36 := u9x0 (d10098 v h) b34 b3 b306 (neg2 b20) b7 (neg2 b168) (neg2 b18) b2
  have b189 : ¬ v 189 := u6x1 (d9847 v h) b57 (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b194 : v 194 := u5x3 h.g40.c5197 b10 b122 b45 b230
  exact u5x5 (d10235 v h) (neg2 b194) b33 b34 b153 b2

theorem d10402 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : v 18 := u8x0 (d10395 v h) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u8x0 (d10396 v h) (neg2 b18) b204 (neg2 b5) b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4791 b132 b43 b204 (neg2 b235)
  have b34 : ¬ v 34 := u9x0 (d10399 v h) (neg2 b41) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b136 : ¬ v 136 := u9x0 (d10401 v h) (neg2 b41) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b11 : v 11 := u13x1 (d10400 v h) (neg2 b275) b34 (neg2 b27) b43 (neg2 b240) b25 (neg2 b26) (neg2 b168) b3 b7 (neg2 b235) b2
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  exact u5x5 h.g34.c4421 b2 b34 b153 b189 (neg2 b230)

theorem d10403 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 240 ∨ v 25 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 153 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  exact u6x6 (d10074 v h) (neg2 b189) b25 b28 (neg2 b240) b7 (neg2 b168)

theorem d10404 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 59 ∨ ¬ v 57 ∨ v 41 ∨ ¬ v 240 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b4 : ¬ v 4 := u8x0 (d10394 v h) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) (neg2 b168) b153 b7
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b20 : ¬ v 20 := u9x0 (d10403 v h) (neg2 b34) (neg2 b240) b25 (neg2 b18) (neg2 b26) (neg2 b168) b153 b7
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b127 : v 127 := u5x1 h.g39.c5026 b20 (neg2 b168) b199 (neg2 b240)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b300 : ¬ v 300 := u3x0 h.g48.c6757 (neg2 b212) b62
  have b384 : ¬ v 384 := u3x0 h.g56.c7454 (neg2 b212) b62
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10405 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b18 : v 18 := u8x0 (d10395 v h) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b240 : v 240 := u8x0 (d10396 v h) (neg2 b18) b204 (neg2 b5) b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b41 : ¬ v 41 := u8x0 (d10402 v h) b204 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b225 : ¬ v 225 := u4x2 (d8039 v h) b204 b25 b41
  have b57 : v 57 := u4x3 (d8040 v h) b204 b25 b41
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b34 : ¬ v 34 := u13x0 (d10404 v h) b59 (neg2 b57) b41 (neg2 b240) (neg2 b18) (neg2 b26) (neg2 b168) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b28 : v 28 := u6x2 (d10074 v h) (neg2 b189) b25 (neg2 b240) b7 (neg2 b168)
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  exact u4x4 h.g6.c541 (neg2 b26) (neg2 b28) (neg2 b42) (neg2 b44)

theorem d10406 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 212 ∨ v 189 ∨ v 11 ∨ ¬ v 244 ∨ ¬ v 168 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d10407 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 6 ∨ ¬ v 212 ∨ v 25 ∨ v 325 ∨ v 323 ∨ v 209 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b209 : ¬ v 209 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b50 : v 50 := u8x0 (d10034 v h) b353 b381 (neg2 b212) b379 b351 b209 (neg2 b158)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b49 : ¬ v 49 := u14x8 (d9971 v h) (neg2 b50) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b7 (neg2 b34) (neg2 b127) b272 (neg2 b1)
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d10408 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 212 ∨ v 189 ∨ v 25 ∨ v 325 ∨ v 11 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b51 : v 51 := u19x0 (d10407 v h) (neg2 b6) (neg2 b212) b25 b325 b323 b209 b230 (neg2 b244) (neg2 b127) (neg2 b168) b43 (neg2 b34) b240 (neg2 b204) b3 b7 b199 (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b4 : v 4 := u13x1 (d10406 v h) (neg2 b51) (neg2 b6) (neg2 b212) b189 b11 (neg2 b244) (neg2 b168) (neg2 b204) (neg2 b5) b3 b7 (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  exact u5x5 h.g38.c4911 b7 b36 b153 (neg2 b204) b225

theorem d10409 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 127 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 18 ∨ v 43 ∨ v 19 ∨ ¬ v 235 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b194 : v 194 := u5x3 h.g37.c4737 b6 (neg2 b127) b43 (neg2 b235)
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g10.c1120 b6 b73 (neg2 b70) b75 b76

theorem d10410 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 25 ∨ v 11 ∨ ¬ v 6 ∨ ¬ v 276 ∨ ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b212 : ¬ v 212 := u19x1 (d10408 v h) (neg2 b6) b189 b25 b325 b11 b230 (neg2 b244) (neg2 b127) (neg2 b168) b43 (neg2 b34) b240 (neg2 b204) (neg2 b5) b3 b7 b199 (neg2 b1)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b176 : v 176 := u4x1 h.g41.c5422 b140 b212 b248
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  exact u4x4 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b60) (neg2 b62)

theorem d10411 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 11 ∨ ¬ v 6 ∨ ¬ v 276 ∨ ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b189 : v 189 := u16x0 (d10410 v h) b25 b11 (neg2 b6) (neg2 b276) (neg2 b127) (neg2 b168) b43 (neg2 b34) b240 (neg2 b204) (neg2 b5) b3 b7 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b30 : v 30 := u3x2 h.g45.c6509 (neg2 b270) (neg2 b176)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d10412 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 6 ∨ ¬ v 276 ∨ ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b25 : v 25 := u15x0 (d10411 v h) b11 (neg2 b6) (neg2 b276) (neg2 b127) (neg2 b168) b43 (neg2 b34) b240 (neg2 b204) (neg2 b5) b3 b7 b199 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4797 b27 b132 b43 (neg2 b235)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  exact u13x13 (d10406 v h) (neg2 b51) b4 (neg2 b6) (neg2 b212) b189 b11 (neg2 b244) (neg2 b168) (neg2 b204) (neg2 b5) b3 b7 (neg2 b1)

theorem d10413 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 168 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b6 : v 6 := u10x0 (d10409 v h) (neg2 b127) b282 b338 b366 b18 b43 b19 (neg2 b235) (neg2 b70)
  have b11 : v 11 := u14x0 (d10412 v h) (neg2 b6) (neg2 b276) (neg2 b127) (neg2 b168) b43 (neg2 b34) b240 (neg2 b204) (neg2 b5) b3 b7 b199 (neg2 b1)
  have b194 : v 194 := u9x3 (d10392 v h) (neg2 b11) (neg2 b6) (neg2 b41) (neg2 b265) b18 (neg2 b5) (neg2 b17) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g18.c2249 b43 b73 b74 b75 b76

theorem d10414 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 309 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 312 ∨ v 19 ∨ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2249 b43 b73 b74 b75 b76

theorem d10415 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 18 ∨ ¬ v 168 ∨ ¬ v 41 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b225 : v 225 := u5x4 h.g38.c4929 b7 b36 b44 (neg2 b204)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  exact u7x7 (d10352 v h) b36 b33 (neg2 b225) b345 b317 b373 (neg2 b204)

theorem d10416 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b18 : v 18 := u11x0 (d10413 v h) (neg2 b168) (neg2 b41) (neg2 b34) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u8x0 (d10415 v h) (neg2 b18) (neg2 b168) (neg2 b41) (neg2 b34) (neg2 b204) b7 (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b309 : v 309 := u11x1 (d10414 v h) b20 (neg2 b168) b43 (neg2 b204) b368 b340 b284 b312 b19 b267
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : ¬ v 127 := u3x1 h.g49.c6830 (neg2 b309) b19
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d10417 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 365 ∨ v 337 ∨ v 281 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 74 ∨ v 43 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 284 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g18.c2249 b43 b73 b74 b75 b76

theorem d10418 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 204 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 267 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b20 : v 20 := u13x0 (d10417 v h) b365 b337 b281 b282 b338 b366 b74 b43 (neg2 b204) b368 b340 b284
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d10419 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 189 ∨ ¬ v 276 ∨ ¬ v 18 ∨ v 168 ∨ v 43 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  exact u12x12 (d9991 v h) (neg2 b26) (neg2 b6) b3 (neg2 b276) b189 b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b34) (neg2 b1)

theorem d10420 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 276 ∨ v 285 ∨ ¬ v 127 ∨ ¬ v 18 ∨ ¬ v 271 ∨ v 168 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b49 : ¬ v 49 := u13x0 (d10419 v h) b189 (neg2 b276) (neg2 b18) b168 b43 (neg2 b34) b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b51 : v 51 := u5x3 h.g37.c4779 b27 b132 b168 (neg2 b235)
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b44 : v 44 := u14x1 (d9944 v h) (neg2 b37) (neg2 b50) b348 b376 (neg2 b41) b230 (neg2 b244) (neg2 b25) b168 b240 b132 (neg2 b34) b2
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  exact u11x11 (d9987 v h) b28 b78 b370 b342 b344 b372 b36 b369 b341 b77 (neg2 b204)

theorem d10421 (v : Nat → Prop) (h : Inputs v) : v 136 ∨ ¬ v 127 ∨ ¬ v 18 ∨ ¬ v 271 ∨ v 168 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 240 ∨ v 275 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : ¬ v 136 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b189 : v 189 := u17x0 (d10420 v h) (neg2 b276) b285 (neg2 b127) (neg2 b18) (neg2 b271) b168 (neg2 b41) (neg2 b34) b240 (neg2 b204) (neg2 b5) b3 b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b51 : v 51 := u5x3 h.g37.c4779 b27 b132 b168 (neg2 b235)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b6 : v 6 := u5x0 h.g36.c4710 b122 b43 b194 (neg2 b235)
  exact u4x4 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d10422 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 168 ∨ v 240 ∨ ¬ v 5 ∨ v 132 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b25 : ¬ v 25 := u7x1 (d9892 v h) (neg2 b9) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4788 b132 (neg2 b163) b51 (neg2 b235)
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d10423 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b168 : ¬ v 168 := u10x0 (d10416 v h) (neg2 b41) (neg2 b34) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b18 : v 18 := u9x0 (d10418 v h) b43 (neg2 b41) (neg2 b204) b19 (neg2 b17) (neg2 b235) b267 b2
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : ¬ v 127 := u16x1 (d10421 v h) b136 (neg2 b18) (neg2 b271) b168 (neg2 b41) (neg2 b34) b240 b275 (neg2 b204) (neg2 b5) b3 b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b49 : ¬ v 49 := u13x0 (d10419 v h) b189 (neg2 b276) (neg2 b18) b168 b43 (neg2 b34) b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b62 : v 62 := u5x4 h.g42.c5608 b22 b127 b46 (neg2 b212)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b36 : ¬ v 36 := u13x2 (d9891 v h) (neg2 b37) (neg2 b8) b194 (neg2 b25) b168 (neg2 b41) (neg2 b244) (neg2 b50) b240 b132 (neg2 b34) b122
  have b60 : ¬ v 60 := u4x2 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b62)
  exact u5x5 h.g38.c4913 b7 b36 b153 (neg2 b204) b60

theorem d10424 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 41 ∨ v 275 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 19 ∨ v 3 ∨ ¬ v 17 ∨ v 267 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b367 : ¬ v 367 := u3x0 h.g54.c7309 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10426 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 312 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10427 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ v 33 ∨ ¬ v 18 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 3 ∨ v 7 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b225 : ¬ v 225 := u6x0 (d10117 v h) b41 b4 b33 b3 b2
  exact u5x5 h.g38.c4911 b7 b36 b153 (neg2 b204) b225

theorem d10428 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 33 ∨ ¬ v 18 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 312 ∨ v 19 ∨ v 3 ∨ v 7 ∨ v 267 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u10x0 (d10427 v h) (neg2 b8) b33 (neg2 b18) b41 (neg2 b34) (neg2 b204) b3 b7 b2
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  exact u11x11 (d10426 v h) b20 b365 b337 b309 b281 (neg2 b168) (neg2 b204) b368 b340 b284 b312

theorem d10429 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b41 : ¬ v 41 := u9x0 (d10423 v h) (neg2 b34) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b18 : v 18 := u11x0 (d10424 v h) b41 b275 b368 b340 b284 b19 b3 (neg2 b17) b267 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b168 : ¬ v 168 := u15x0 (d10428 v h) b33 (neg2 b18) b41 (neg2 b34) (neg2 b204) b368 b340 b284 b312 b19 b3 b7 b267 b2
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : v 43 := u13x5 (d10419 v h) (neg2 b49) b189 (neg2 b276) (neg2 b18) b168 (neg2 b34) b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b225 : ¬ v 225 := u5x0 (d10287 v h) b86 b42 b41 b3
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b12 : ¬ v 12 := u4x1 h.g3.c263 (neg2 b4) (neg2 b34) (neg2 b38)
  have b176 : v 176 := u4x1 h.g41.c5422 b140 b212 b248
  exact u3x3 h.g45.c6443 (neg2 b262) (neg2 b176) b12

theorem d10430 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 168 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 204 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 267 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b20 : v 20 := u11x0 (d10414 v h) b309 (neg2 b168) b43 (neg2 b204) b368 b340 b284 b312 b19 b267
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d10431 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 43 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 204 ∨ v 19 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 267 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u9x0 (d10418 v h) b43 (neg2 b41) (neg2 b204) b19 (neg2 b17) (neg2 b235) b267 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b127 : ¬ v 127 := u9x0 (d10430 v h) (neg2 b168) b43 (neg2 b41) (neg2 b204) b19 (neg2 b17) (neg2 b235) b267
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b36 : v 36 := u10x0 (d10136 v h) b34 (neg2 b17) (neg2 b20) b3 (neg2 b8) (neg2 b204) b7 (neg2 b18) b2
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d10432 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 127 ∨ v 43 ∨ ¬ v 204 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d10433 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 225 ∨ v 230 ∨ v 168 ∨ v 42 ∨ ¬ v 18 ∨ v 43 ∨ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4797 b132 b43 b51 (neg2 b235)
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b26 : v 26 := u5x0 h.g36.c4606 b34 b42 b50 b240
  have b4 : v 4 := u10x0 (d9986 v h) (neg2 b6) (neg2 b225) b3 (neg2 b27) b168 b240 b132 (neg2 b5) b2
  exact u4x4 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d10434 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 127 ∨ v 168 ∨ ¬ v 18 ∨ ¬ v 41 ∨ v 240 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : v 44 := u5x0 (d10432 v h) (neg2 b127) b43 (neg2 b204) (neg2 b235)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b28 : ¬ v 28 := u4x1 h.g6.c535 (neg2 b25) (neg2 b41) (neg2 b44)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g10.c1002 b7 b9 b78 b79 b80

theorem d10435 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 230 ∨ v 168 ∨ v 42 ∨ ¬ v 18 ∨ v 43 ∨ v 34 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b189 : ¬ v 189 := u4x2 (d8023 v h) b168 b240 b25
  have b225 : ¬ v 225 := u15x1 (d10433 v h) (neg2 b49) b230 b168 b42 (neg2 b18) b43 b34 b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b235) (neg2 b1)
  exact u5x5 h.g34.c4429 b2 b34 (neg2 b158) b189 b225

theorem d10436 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u8x0 (d10429 v h) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b18 : v 18 := u9x0 (d10418 v h) b43 (neg2 b41) (neg2 b204) b19 (neg2 b17) (neg2 b235) b267 b2
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b168 : ¬ v 168 := u12x0 (d10431 v h) b43 (neg2 b41) b34 (neg2 b204) b19 b3 b7 (neg2 b17) (neg2 b235) b267 b2
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b25 : v 25 := u14x0 (d10435 v h) b230 b168 b42 (neg2 b18) b43 b34 b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b127 : ¬ v 127 := u12x1 (d10434 v h) (neg2 b25) b168 (neg2 b18) (neg2 b41) b240 (neg2 b204) (neg2 b5) b7 (neg2 b17) (neg2 b235) (neg2 b1)
  have b51 : v 51 := u5x3 h.g37.c4779 b27 b132 b168 (neg2 b235)
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b22 : ¬ v 22 := u8x0 (d10365 v h) b240 (neg2 b25) (neg2 b50) b132 (neg2 b17) b168 (neg2 b18)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b58)
  have b60 : ¬ v 60 := u4x2 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b62)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10437 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 41 ∨ v 34 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : ¬ v 225 := u6x0 (d10206 v h) b41 b34 b33 b3 b122
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10438 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 18 ∨ v 34 ∨ ¬ v 204 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u10x0 (d10136 v h) b34 (neg2 b17) (neg2 b20) b3 (neg2 b8) (neg2 b204) b7 (neg2 b18) b2
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d10439 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 33 ∨ ¬ v 18 ∨ v 34 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 312 ∨ v 19 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 267 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u10x0 (d10438 v h) (neg2 b8) (neg2 b33) (neg2 b18) b34 (neg2 b204) b3 b7 (neg2 b17) b2
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  exact u11x11 (d10426 v h) b20 b365 b337 b309 b281 (neg2 b168) (neg2 b204) b368 b340 b284 b312

theorem d10440 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u8x0 (d10429 v h) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b41 : ¬ v 41 := u8x0 (d10436 v h) b240 (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b18 : v 18 := u11x0 (d10424 v h) b41 b275 b368 b340 b284 b19 b3 (neg2 b17) b267 (neg2 b1)
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b168 : ¬ v 168 := u15x0 (d10439 v h) (neg2 b33) (neg2 b18) b34 (neg2 b204) b368 b340 b284 b312 b19 b3 b7 (neg2 b17) b267 b2
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b290 : ¬ v 290 := u3x0 h.g47.c6671 (neg2 b194) b34
  have b374 : ¬ v 374 := u3x0 h.g55.c7367 (neg2 b194) b34
  have b346 : ¬ v 346 := u3x0 h.g52.c7135 (neg2 b194) b34
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10442 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 45 ∨ v 43 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 312 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d10443 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 21 ∨ ¬ v 136 ∨ ¬ v 36 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 312 ∨ ¬ v 5 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b61 : v 61 := u5x4 h.g40.c5307 b21 (neg2 b136) b45 b199
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b20 : v 20 := u13x0 (d10442 v h) b45 b43 b310 b366 b338 b365 b337 b309 (neg2 b204) b368 b340 b312
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d10444 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 306 ∨ ¬ v 240 ∨ ¬ v 204 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d10445 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 43 ∨ v 35 ∨ ¬ v 44 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 36 ∨ ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 312 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b45 : v 45 := u13x1 (d10442 v h) b20 b43 b310 b366 b338 b365 b337 b309 (neg2 b204) b368 b340 b312
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d10446 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b204 : v 204 := u7x0 (d10405 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b240 : v 240 := u7x0 (d10440 v h) (neg2 b5) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b41 : ¬ v 41 := u14x0 (d10443 v h) b310 b366 b338 b21 (neg2 b136) (neg2 b36) (neg2 b204) b368 b340 b312 (neg2 b5) b199 (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b8 : v 8 := u5x0 (d10444 v h) b306 (neg2 b240) (neg2 b204) b3
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b20 : v 20 := u15x0 (d10445 v h) b43 b35 (neg2 b44) b310 b366 b338 b365 b337 b309 (neg2 b36) (neg2 b204) b368 b340 b312
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  exact u5x5 (d10288 v h) b42 b34 b41 b3 b2

theorem d10447 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 240 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ v 7 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b43 : ¬ v 43 := u12x1 (d10097 v h) (neg2 b34) b3 b240 b306 (neg2 b20) (neg2 b163) b5 b7 (neg2 b168) (neg2 b18) b2
  exact u11x11 (d10086 v h) (neg2 b34) b36 b43 b3 b240 b306 (neg2 b163) b5 b7 (neg2 b168) b2

theorem d10448 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b36 : v 36 := u9x0 (d10098 v h) b34 b3 b306 (neg2 b20) b7 (neg2 b168) (neg2 b18) b2
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d10449 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 266 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b34 : v 34 := u12x0 (d10448 v h) (neg2 b20) (neg2 b168) b306 (neg2 b18) (neg2 b163) b5 b3 b7 (neg2 b17) (neg2 b235) b2
  have b240 : ¬ v 240 := u9x2 (d10403 v h) (neg2 b20) (neg2 b34) b25 (neg2 b18) (neg2 b26) (neg2 b168) b153 b7
  exact u11x11 (d10447 v h) (neg2 b34) b240 (neg2 b20) (neg2 b168) b306 (neg2 b18) (neg2 b163) b5 b3 b7 b2

theorem d10450 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 240 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d10446 v h) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : ¬ v 270 := u8x0 (d10449 v h) (neg2 b266) b5 b3 b7 (neg2 b17) (neg2 b235) b2
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b168 : ¬ v 168 := u11x3 (d10447 v h) (neg2 b34) b240 (neg2 b20) b306 (neg2 b18) (neg2 b163) b5 b3 b7 b2
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b35 : v 35 := u6x1 (d10324 v h) b36 (neg2 b225) b33 (neg2 b204) (neg2 b163)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b41 : v 41 := u6x1 (d10117 v h) (neg2 b225) b4 b33 b3 b2
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b22 : ¬ v 22 := u9x0 (d10243 v h) b240 (neg2 b30) (neg2 b225) (neg2 b17) b132 b168 (neg2 b18) (neg2 b158)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b61 : v 61 := u5x4 h.g40.c5307 b21 (neg2 b136) b45 b199
  have b62 : v 62 := u5x4 h.g42.c5605 b22 b127 b46 b199
  exact u4x4 h.g2.c191 (neg2 b9) (neg2 b11) (neg2 b61) (neg2 b62)

theorem d10452 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 349 ∨ v 377 ∨ v 155 ∨ v 348 ∨ v 376 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d10453 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ v 345 ∨ v 317 ∨ v 373 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u5x3 h.g36.c4674 b5 b35 (neg2 b163) (neg2 b235)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d10454 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 204 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b35 : v 35 := u8x0 (d10453 v h) b33 b345 b317 b373 (neg2 b163) b5 (neg2 b235)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10455 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 33 ∨ v 345 ∨ v 317 ∨ v 373 ∨ ¬ v 204 ∨ v 153 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  exact u7x7 (d10352 v h) b36 b33 (neg2 b225) b345 b317 b373 (neg2 b204)

theorem d10456 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 34 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 204 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b20 : ¬ v 20 := u13x0 (d10454 v h) (neg2 b41) b34 (neg2 b204) b306 (neg2 b18) (neg2 b163) b5 b3 b7 (neg2 b17) (neg2 b235) b2
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b36 : v 36 := u8x0 (d10455 v h) b33 b345 b317 b373 (neg2 b204) b153 b7
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b203 : ¬ v 203 := u3x0 h.g29.c3781 (neg2 b68) b7
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b202 : v 202 := u5x3 h.g29.c3788 (neg2 b204) b200 b201 b203
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b91 : ¬ v 91 := u3x1 h.g26.c3513 (neg2 b161) b51
  exact u2x2 h.g29.c3772 (neg2 b202) b91

theorem d10457 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 204 ∨ v 306 ∨ ¬ v 18 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d10458 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 365 ∨ v 2 ∨ v 337 ∨ v 309 ∨ ¬ v 204 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b41 : ¬ v 41 := u15x0 (d10456 v h) b34 b365 b337 b309 (neg2 b204) b306 (neg2 b18) (neg2 b163) b5 b3 b7 (neg2 b17) (neg2 b235) b2
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b20 : ¬ v 20 := u10x0 (d10457 v h) (neg2 b33) b34 (neg2 b204) b306 (neg2 b18) b3 b7 (neg2 b17) b2
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b33) (neg2 b35)

theorem d10459 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b5 : ¬ v 5 := u6x0 (d10446 v h) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b270 : ¬ v 270 := u8x0 (d10449 v h) (neg2 b266) b5 b3 b7 (neg2 b17) (neg2 b235) b2
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b34 : v 34 := u14x0 (d10458 v h) b365 b2 b337 b309 (neg2 b204) b306 (neg2 b18) (neg2 b163) b5 b3 b7 (neg2 b17) (neg2 b235)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b240 : v 240 := u7x1 (d10450 v h) (neg2 b34) b3 b7 (neg2 b17) b199 (neg2 b1)
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d10460 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 43 ∨ v 338 ∨ v 282 ∨ v 366 ∨ ¬ v 26 ∨ v 204 ∨ v 365 ∨ v 337 ∨ v 281 ∨ v 361 ∨ v 333 ∨ v 305 ∨ v 364 ∨ v 308 ∨ v 336 ∨ v 368 ∨ v 340 ∨ v 284 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g10.c1120 b6 b73 (neg2 b70) b75 b76

theorem d10461 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 34 ∨ v 204 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b43 : v 43 := u10x6 (d10409 v h) b6 (neg2 b127) b282 b338 b366 b18 b19 (neg2 b235) (neg2 b70)
  have b240 : v 240 := u24x0 (d10460 v h) (neg2 b43) b338 b282 b366 (neg2 b26) b204 b365 b337 b281 b361 b333 b305 b364 b308 b336 b368 b340 b284 (neg2 b5) (neg2 b3) b132 (neg2 b17) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g39.c5080 b20 (neg2 b168) b199 (neg2 b240)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b339 : ¬ v 339 := u3x0 h.g51.c7080 (neg2 b208) b21
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b230 : v 230 := u5x4 h.g41.c5522 b12 b122 b46 b194
  exact u12x12 (d10009 v h) (neg2 b230) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18

theorem d10462 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ v 204 ∨ v 273 ∨ v 305 ∨ ¬ v 5 ∨ ¬ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b240 : v 240 := u8x0 (d10396 v h) (neg2 b18) b204 (neg2 b5) b132 (neg2 b17) (neg2 b235) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b43 : v 43 := u5x2 h.g36.c4710 b6 b122 b194 (neg2 b235)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b57 : v 57 := u4x3 (d8040 v h) b204 b25 b41
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  exact u5x5 h.g41.c5527 b12 b122 b46 (neg2 b212) b62

theorem d10463 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 194 ∨ v 230 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d10464 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b18 : ¬ v 18 := u11x0 (d10462 v h) (neg2 b26) b204 b273 b305 (neg2 b5) (neg2 b3) b7 (neg2 b17) (neg2 b235) (neg2 b1)
  have b43 : v 43 := u10x6 (d10409 v h) b6 (neg2 b127) b282 b338 b366 b18 b19 (neg2 b235) (neg2 b70)
  have b34 : ¬ v 34 := u8x1 (d10461 v h) b18 b204 (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u24x0 (d10460 v h) (neg2 b43) b338 b282 b366 (neg2 b26) b204 b365 b337 b281 b361 b333 b305 b364 b308 b336 b368 b340 b284 (neg2 b5) (neg2 b3) b132 (neg2 b17) (neg2 b1)
  have b230 : ¬ v 230 := u5x4 h.g35.c4502 b18 b34 b163 b199
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b11 : ¬ v 11 := u7x0 (d10463 v h) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b306 : v 306 := u5x2 h.g49.c6826 (neg2 b70) b305 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b30 : v 30 := u3x2 h.g45.c6509 (neg2 b270) (neg2 b176)
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d10465 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 347 ∨ v 375 ∨ v 123 ∨ v 373 ∨ v 345 ∨ ¬ v 204 ∨ ¬ v 127 ∨ v 124 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b125 : ¬ v 125 := u2x0 h.g23.c3275 b83
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d10466 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b43 : v 43 := u10x6 (d10409 v h) b6 (neg2 b127) b282 b338 b366 b18 b19 (neg2 b235) (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u6x0 (d10464 v h) (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b33 : ¬ v 33 := u4x2 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b62 : v 62 := u5x4 h.g42.c5650 b22 b38 (neg2 b176) b199
  have b345 : ¬ v 345 := u3x0 h.g52.c7131 (neg2 b176) b38
  have b373 : ¬ v 373 := u3x0 h.g55.c7363 (neg2 b176) b38
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b57 : ¬ v 57 := u4x2 h.g4.c341 (neg2 b3) (neg2 b12) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b59 : ¬ v 59 := u4x2 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b60)
  have b225 : v 225 := u5x4 h.g41.c5486 b11 b38 (neg2 b176) b189
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b36 : v 36 := u9x0 (d10465 v h) b347 b375 b123 b373 b345 (neg2 b204) (neg2 b127) b124
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b107 : ¬ v 107 := u7x0 (d9841 v h) b93 b58 b59 b155 b18 b2
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b71 : ¬ v 71 := u3x1 h.g22.c3178 (neg2 b111) b8
  have b37 : ¬ v 37 := u8x0 (d10355 v h) b67 (neg2 b36) (neg2 b60) (neg2 b44) b57 b41 b66
  have b68 : ¬ v 68 := u4x3 (d7863 v h) b71 b2 b11
  exact u5x5 h.g15.c1834 b33 b37 b38 b67 b68

theorem d10467 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 282 ∨ v 338 ∨ v 366 ∨ ¬ v 204 ∨ v 365 ∨ v 337 ∨ v 281 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inl z))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g10.c1120 b6 b73 (neg2 b70) b75 b76

theorem d10468 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 33 ∨ v 383 ∨ v 355 ∨ v 57 ∨ v 34 ∨ ¬ v 204 ∨ v 7 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b225 : ¬ v 225 := u7x2 (d10352 v h) b36 b33 b345 b317 b373 (neg2 b204)
  have b153 : v 153 := u8x6 (d10455 v h) b36 b33 b345 b317 b373 (neg2 b204) b7
  have b189 : v 189 := u5x3 h.g34.c4429 b2 b34 (neg2 b158) b225
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d10470 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 168 ∨ v 240 ∨ ¬ v 3 ∨ v 132 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c225 (neg2 b3) (neg2 b4) (neg2 b26)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

theorem d10471 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u6x0 (d10464 v h) (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b43 : v 43 := u10x6 (d10409 v h) b6 (neg2 b127) b282 b338 b366 b18 b19 (neg2 b235) (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b20 : v 20 := u13x0 (d10467 v h) b282 b338 b366 (neg2 b204) b365 b337 b281 b368 b340 b284 b6 (neg2 b70)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b34 : ¬ v 34 := u8x1 (d10466 v h) b8 b18 (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b306 : v 306 := u5x3 (d10312 v h) b11 (neg2 b276) b307 (neg2 b70)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b58 : v 58 := u5x4 h.g35.c4503 b18 b34 b163 b199
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b319 : ¬ v 319 := u2x0 h.g50.c6909 b248
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b38 : v 38 := u5x1 h.g42.c5641 b22 b163 b199 b62
  have b355 : ¬ v 355 := u3x0 h.g53.c7214 (neg2 b176) b62
  have b383 : ¬ v 383 := u3x0 h.g56.c7446 (neg2 b176) b62
  have b33 : ¬ v 33 := u4x2 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b38)
  have b36 : v 36 := u9x0 (d10468 v h) b33 b383 b355 b57 b34 (neg2 b204) b7 b2
  have b35 : ¬ v 35 := u4x0 h.g7.c630 (neg2 b36) (neg2 b43) (neg2 b44)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b26 : ¬ v 26 := u7x0 (d10470 v h) (neg2 b12) (neg2 b4) b168 b240 (neg2 b3) b132
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b49 : ¬ v 49 := u4x2 h.g3.c309 (neg2 b3) (neg2 b4) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b25 : v 25 := u4x1 (d8045 v h) (neg2 b225) b41 b49
  have b30 : v 30 := u5x0 h.g42.c5672 b132 b168 b54 b240
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d10472 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b204 : v 204 := u6x0 (d10464 v h) (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b18 : v 18 := u6x0 (d10471 v h) (neg2 b5) b7 (neg2 b17) b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b43 : v 43 := u5x2 h.g36.c4710 b6 b122 b194 (neg2 b235)
  have b11 : ¬ v 11 := u7x0 (d10463 v h) b194 b230 (neg2 b43) (neg2 b5) (neg2 b3) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b168 : ¬ v 168 := u11x5 (d10426 v h) b20 b365 b337 b309 b281 (neg2 b204) b368 b340 b284 b312
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b25 : ¬ v 25 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b30)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  exact u8x8 (d10034 v h) b50 b353 b381 (neg2 b212) b379 b351 b209 (neg2 b158)

theorem d10473 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 266 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d10474 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 240 ∨ ¬ v 20 ∨ v 305 ∨ ¬ v 204 ∨ v 168 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 3 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : ¬ v 35 := u11x0 (d10381 v h) (neg2 b34) b132 b240 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) b168 (neg2 b18) (neg2 b158)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b225 : ¬ v 225 := u12x2 (d10327 v h) (neg2 b20) b305 (neg2 b34) (neg2 b204) b132 (neg2 b17) (neg2 b3) b306 (neg2 b163) (neg2 b18) b2
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  exact u8x8 (d10341 v h) b35 b319 b347 b375 b225 b33 (neg2 b163) b5

theorem d10475 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 43 ∨ v 41 ∨ v 155 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  exact u8x8 (d10452 v h) b43 b349 b377 b155 b348 b376 (neg2 b235) b2

theorem d10476 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 34 ∨ ¬ v 20 ∨ ¬ v 204 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ ¬ v 3 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  exact u11x11 (d10350 v h) (neg2 b20) (neg2 b58) (neg2 b225) (neg2 b204) b7 (neg2 b17) (neg2 b3) b306 (neg2 b163) (neg2 b18) (neg2 b1)

theorem d10477 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b3 : v 3 := u5x0 (d10459 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10472 v h) b7 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b168 : ¬ v 168 := u5x0 (d10473 v h) (neg2 b266) (neg2 b3) (neg2 b17) (neg2 b262)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b20 : v 20 := u12x10 (d9401 v h) (neg2 b204) b368 b340 b312 b310 b366 b338 b365 b337 b309 b5
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u8x0 (d10347 v h) b307 b8 b275 b7 (neg2 b3) b306 (neg2 b1)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b41 : ¬ v 41 := u4x2 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b44)
  have b34 : ¬ v 34 := u15x0 (d10474 v h) b240 (neg2 b20) b305 (neg2 b204) b168 b306 (neg2 b18) (neg2 b163) b5 (neg2 b3) b132 (neg2 b17) (neg2 b235) b2
  have b189 : v 189 := u11x0 (d10476 v h) b34 (neg2 b20) (neg2 b204) b306 (neg2 b18) (neg2 b163) (neg2 b3) b7 (neg2 b17) (neg2 b1)
  have b25 : v 25 := u4x3 (d8023 v h) b168 b240 (neg2 b189)
  have b225 : ¬ v 225 := u3x1 (d10349 v h) (neg2 b189) b41
  have b43 : v 43 := u6x1 (d10475 v h) (neg2 b189) b41 b155 (neg2 b235) b2
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b51 : v 51 := u5x3 h.g37.c4779 b27 b132 b168 (neg2 b235)
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  exact u4x4 h.g8.c715 (neg2 b43) (neg2 b45) (neg2 b51) (neg2 b53)

theorem d10478 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 271 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b269 : ¬ v 269 := u4x0 (d10212 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b43 : v 43 := u10x6 (d10409 v h) b6 (neg2 b127) b282 b338 b366 b18 b19 (neg2 b235) (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b275 : v 275 := u11x2 (d10424 v h) b18 b41 b368 b340 b284 b19 b3 (neg2 b17) b267 (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b34 : v 34 := u5x1 h.g35.c4511 b18 (neg2 b158) b199 (neg2 b230)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b36 : v 36 := u5x1 h.g39.c5090 b20 b44 b199 b60
  have b4 : v 4 := u10x2 (d10118 v h) b194 b41 (neg2 b36) (neg2 b17) b163 b3 (neg2 b7) b199 (neg2 b1)
  exact u4x4 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34) (neg2 b36)

theorem d10479 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 4 ∨ v 273 ∨ v 127 ∨ v 22 ∨ v 8 ∨ ¬ v 132 ∨ v 305 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g39.c5063 b20 (neg2 b132) b44 b199
  have b11 : v 11 := u8x1 (d10222 v h) b4 b44 b273 (neg2 b132) b8 b305 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g2.c188 (neg2 b7) (neg2 b11) (neg2 b60)
  exact u5x5 h.g42.c5605 b22 b127 b46 b199 b62

theorem d10480 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 34 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u7x0 (d10478 v h) b271 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : v 132 := u8x4 (d10396 v h) b240 (neg2 b18) b204 (neg2 b5) (neg2 b17) (neg2 b235) (neg2 b1)
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b25 : v 25 := u4x3 (d8020 v h) b240 b168 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b22 : ¬ v 22 := u8x0 (d10371 v h) b240 (neg2 b34) (neg2 b25) b204 (neg2 b17) b168 (neg2 b18)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b127 : ¬ v 127 := u4x1 (d10212 v h) (neg2 b269) (neg2 b5) (neg2 b1)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b41 : ¬ v 41 := u11x0 (d10479 v h) b4 b273 b127 b22 b8 (neg2 b132) b305 (neg2 b17) b199 (neg2 b1)
  have b11 : v 11 := u13x0 (d10220 v h) b41 (neg2 b17) (neg2 b269) b204 (neg2 b163) (neg2 b34) b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5720 b30 b38 b168 b204 b240

theorem d10481 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 240 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b36 : v 36 := u5x1 h.g39.c5071 b20 b163 b199 (neg2 b240)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b43 : v 43 := u5x2 h.g36.c4710 b6 b122 b194 (neg2 b235)
  have b41 : v 41 := u10x1 (d10118 v h) b194 b4 (neg2 b36) (neg2 b17) b163 b3 (neg2 b7) b199 (neg2 b1)
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d10482 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u7x0 (d10478 v h) b271 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b240 : v 240 := u8x0 (d10480 v h) (neg2 b34) b204 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u8x0 (d10481 v h) (neg2 b240) (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b163 : v 163 := u5x2 h.g39.c5044 b20 (neg2 b132) b199 (neg2 b240)
  have b44 : v 44 := u5x2 h.g39.c5062 b20 (neg2 b132) b199 (neg2 b240)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b11 : v 11 := u13x0 (d10220 v h) b41 (neg2 b17) (neg2 b269) b204 (neg2 b163) (neg2 b34) b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b194 : ¬ v 194 := u13x0 (d9402 v h) b78 b344 b288 b372 b36 b285 b369 b341 b370 b286 b342 b26
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b62 : v 62 := u5x4 h.g42.c5578 b12 b38 b46 b194
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d10483 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 34 ∨ ¬ v 18 ∨ v 204 ∨ ¬ v 5 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : v 132 := u8x4 (d10396 v h) b240 (neg2 b18) b204 (neg2 b5) (neg2 b17) (neg2 b235) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4591 b34 (neg2 b158) b204 b240
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : v 168 := u4x1 (d8020 v h) b240 b204 b25
  exact u3x3 h.g45.c6474 (neg2 b266) (neg2 b168) b20

theorem d10484 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u7x0 (d10478 v h) b271 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b34 : ¬ v 34 := u7x0 (d10482 v h) b204 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u8x0 (d10483 v h) b34 (neg2 b18) b204 (neg2 b5) (neg2 b17) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b127 : v 127 := u5x1 h.g39.c5017 b20 b163 b199 (neg2 b240)
  have b36 : v 36 := u5x1 h.g39.c5071 b20 b163 b199 (neg2 b240)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  have b43 : v 43 := u7x0 (d10126 v h) b34 b33 (neg2 b127) b6 b153 b2
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d10485 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u7x0 (d10478 v h) b271 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b34 : ¬ v 34 := u7x0 (d10482 v h) b204 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u8x0 (d10483 v h) b34 (neg2 b18) b204 (neg2 b5) (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u7x0 (d10484 v h) b204 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b163 : v 163 := u5x2 h.g39.c5044 b20 (neg2 b132) b199 (neg2 b240)
  have b44 : v 44 := u5x2 h.g39.c5062 b20 (neg2 b132) b199 (neg2 b240)
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b41 : v 41 := u13x2 (d10233 v h) b204 b285 (neg2 b17) (neg2 b163) b34 b3 (neg2 b7) (neg2 b5) b168 (neg2 b18) b272 (neg2 b1)
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d10486 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 368 ∨ v 340 ∨ v 284 ∨ v 19 ∨ v 267 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10487 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 127 ∨ ¬ v 204 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  exact u5x5 (d10432 v h) b44 (neg2 b127) b43 (neg2 b204) (neg2 b235)

theorem d10488 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 240 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b168 : ¬ v 168 := u11x5 (d10426 v h) b20 b365 b337 b309 b281 (neg2 b204) b368 b340 b284 b312
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b41 : ¬ v 41 := u7x0 (d10487 v h) (neg2 b127) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b235) (neg2 b1)
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b60 : v 60 := u5x4 h.g39.c5072 b20 b36 b163 b199
  exact u4x4 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58) (neg2 b60)

theorem d10489 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 240 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u8x0 (d10488 v h) b240 (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b127 : ¬ v 127 := u7x1 (d10487 v h) (neg2 b41) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b235) (neg2 b1)
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b159 : v 159 := u9x1 (d9851 v h) b59 (neg2 b248) b160 b57 b113 b35 b114 (neg2 b163)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b292 : v 292 := u4x1 h.g47.c6710 (neg2 b85) b293 b294
  have b136 : v 136 := u2x1 h.g47.c6686 (neg2 b292)
  have b132 : ¬ v 132 := u3x1 h.g47.c6690 (neg2 b292) b44
  exact u7x7 (d10422 v h) (neg2 b136) b168 b240 (neg2 b5) b132 b199 (neg2 b1)

theorem d10490 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 41 ∨ v 8 ∨ v 240 ∨ ¬ v 34 ∨ ¬ v 18 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : v 265 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b194 : v 194 := u10x1 (d10231 v h) (neg2 b17) (neg2 b204) (neg2 b127) b8 b3 (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b189 : ¬ v 189 := u5x3 h.g33.c4145 b3 b122 b41 b57
  have b49 : v 49 := u5x3 h.g33.c4148 b3 b122 b41 b57
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b43 : v 43 := u13x5 (d10419 v h) (neg2 b49) b189 (neg2 b276) (neg2 b18) b168 (neg2 b34) b240 (neg2 b5) b3 b132 (neg2 b17) (neg2 b1)
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d10492 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ v 306 ∨ ¬ v 163 ∨ v 41 ∨ v 307 ∨ v 168 ∨ v 240 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b93 : v 93 := u11x1 (d9458 v h) b74 (neg2 b57) b58 b73 b340 b339 b338 b59 b105 (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d10493 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : ¬ v 8 := u8x0 (d10488 v h) b240 (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b41 : ¬ v 41 := u8x0 (d10489 v h) b240 (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b265 : ¬ v 265 := u12x0 (d10490 v h) b41 b8 b240 (neg2 b34) (neg2 b18) (neg2 b204) (neg2 b5) b3 (neg2 b7) (neg2 b17) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b132 : v 132 := u12x0 (d10492 v h) b306 (neg2 b163) b41 b307 b168 b240 (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6599 (neg2 b132) b20
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10494 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b240 : v 240 := u7x0 (d10493 v h) (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u8x0 (d10481 v h) (neg2 b240) (neg2 b34) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b306 : v 306 := u5x1 (d10444 v h) b8 (neg2 b240) (neg2 b204) b3
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b266 : ¬ v 266 := u5x2 (d9410 v h) (neg2 b306) (neg2 b262) (neg2 b18) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b62 : v 62 := u5x4 h.g42.c5650 b22 b38 (neg2 b176) b199
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b194 : v 194 := u10x1 (d10231 v h) (neg2 b17) (neg2 b204) (neg2 b127) b8 b3 (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d10495 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u6x0 (d10494 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b57 : ¬ v 57 := u8x0 (d10210 v h) (neg2 b204) (neg2 b17) (neg2 b127) (neg2 b7) (neg2 b5) (neg2 b18) (neg2 b1)
  have b41 : ¬ v 41 := u7x0 (d10487 v h) (neg2 b127) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b235) (neg2 b1)
  have b189 : ¬ v 189 := u5x3 h.g33.c4145 b3 b122 b41 b57
  have b49 : v 49 := u5x3 h.g33.c4148 b3 b122 b41 b57
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b58 : v 58 := u5x4 h.g35.c4431 b2 b34 (neg2 b158) b189
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  exact u5x5 h.g39.c5078 b20 b36 b163 b52 b60

theorem d10496 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 8 ∨ v 34 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 153 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b127 : ¬ v 127 := u7x1 (d10487 v h) (neg2 b41) (neg2 b204) (neg2 b5) (neg2 b7) (neg2 b235) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b189 : v 189 := u5x3 h.g34.c4421 b2 b34 b153 (neg2 b230)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d10497 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b204 : v 204 := u6x0 (d10485 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10494 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b8 : ¬ v 8 := u6x0 (d10495 v h) (neg2 b5) b3 (neg2 b17) b199 (neg2 b1)
  have b41 : ¬ v 41 := u9x0 (d10496 v h) b8 b34 (neg2 b204) (neg2 b5) b153 (neg2 b17) b199 (neg2 b1)
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10498 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 204 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b225 : v 225 := u5x4 h.g39.c5155 b9 b37 b153 (neg2 b208)
  have b240 : v 240 := u5x4 h.g41.c5395 b29 b37 b168 b204
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d10499 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : ¬ v 34 := u6x0 (d10498 v h) b204 b3 (neg2 b17) b199 (neg2 b1)
  have b240 : v 240 := u5x4 h.g36.c4582 b26 b34 b168 b204
  have b230 : ¬ v 230 := u5x4 h.g36.c4592 b26 b34 (neg2 b158) b204
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d10500 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 59 ∨ ¬ v 8 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 160 ∨ ¬ v 60 ∨ v 19 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b94 : v 94 := u14x7 (d9404 v h) (neg2 b275) b382 b354 b93 b160 (neg2 b8) (neg2 b60) b3 (neg2 b7) (neg2 b235) (neg2 b163) b59 b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3142 (neg2 b94) b59
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b61 : v 61 := u3x2 h.g50.c6989 (neg2 b328) (neg2 b208)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b10 : ¬ v 10 := u4x1 h.g4.c355 (neg2 b8) (neg2 b60) (neg2 b61)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b68 : v 68 := u5x4 h.g10.c1093 b3 b10 (neg2 b70) b67
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  exact u3x3 h.g26.c3516 (neg2 b162) (neg2 b68) b5

theorem d10501 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 60 ∨ ¬ v 41 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u4x3 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b60)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5307 b21 (neg2 b136) b45 b199 b61

theorem d10502 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 275 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 160 ∨ ¬ v 60 ∨ v 19 ∨ ¬ v 6 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  exact u16x16 (d10500 v h) (neg2 b275) b59 (neg2 b8) b382 b354 b326 b93 b160 (neg2 b60) b19 (neg2 b163) b5 b3 (neg2 b7) (neg2 b235) (neg2 b70)

theorem d10503 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b204 : v 204 := u5x0 (d10499 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b136 : ¬ v 136 := u6x0 (d10501 v h) (neg2 b60) (neg2 b41) (neg2 b17) b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b8 : ¬ v 8 := u16x0 (d10502 v h) (neg2 b275) b382 b354 b326 b93 b160 (neg2 b60) b19 (neg2 b6) (neg2 b163) b5 b3 (neg2 b7) (neg2 b235) (neg2 b70)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  exact u8x8 (d10341 v h) b35 b319 b347 b375 b225 b33 (neg2 b163) b5

theorem d10504 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 19 ∨ ¬ v 204 ∨ ¬ v 163 ∨ v 5 ∨ v 20 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  exact u9x9 (d9406 v h) b19 (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5

theorem d10505 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 275 ∨ v 127 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b44 : v 44 := u5x2 h.g39.c5036 b20 b127 b199 b60
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u7x7 (d7829 v h) b46 b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127

theorem d10506 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b204 : v 204 := u5x0 (d10499 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b41 : ¬ v 41 := u6x0 (d10503 v h) (neg2 b34) b3 (neg2 b17) b199 (neg2 b1)
  have b136 : ¬ v 136 := u9x0 (d10504 v h) b19 (neg2 b204) (neg2 b163) b5 b20 (neg2 b17) (neg2 b235) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b44 : v 44 := u5x2 h.g39.c5036 b20 b127 b199 b60
  have b11 : ¬ v 11 := u7x0 (d10505 v h) (neg2 b57) (neg2 b275) b127 (neg2 b17) b199 (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b4 : v 4 := u6x0 (d10281 v h) b11 b273 b41 b3 b2
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  exact u18x18 (d10286 v h) (neg2 b34) b326 b323 (neg2 b4) b298 b295 (neg2 b44) (neg2 b17) b41 (neg2 b7) b3 b306 (neg2 b163) b5 b168 (neg2 b18) b272 (neg2 b1)

theorem d10507 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 275 ∨ v 57 ∨ v 160 ∨ ¬ v 60 ∨ v 34 ∨ ¬ v 204 ∨ ¬ v 163 ∨ v 5 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b19 : v 19 := u16x8 (d10502 v h) (neg2 b8) (neg2 b275) b382 b354 b326 b93 b160 (neg2 b60) (neg2 b6) (neg2 b163) b5 b3 (neg2 b7) (neg2 b235) (neg2 b70)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  exact u7x7 (d10352 v h) b36 b33 (neg2 b225) b345 b317 b373 (neg2 b204)

theorem d10508 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u5x0 (d10506 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b204 : v 204 := u5x0 (d10499 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b136 : ¬ v 136 := u6x0 (d10501 v h) (neg2 b60) (neg2 b41) (neg2 b17) b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b8 : ¬ v 8 := u14x0 (d10507 v h) (neg2 b275) b57 b160 (neg2 b60) b34 (neg2 b204) (neg2 b163) b5 b3 (neg2 b7) (neg2 b17) (neg2 b235) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  exact u4x4 (d9486 v h) b51 (neg2 b163) (neg2 b235) b49

theorem d10509 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 346 ∨ v 374 ∨ v 290 ∨ v 82 ∨ v 345 ∨ v 373 ∨ v 289 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b291 : ¬ v 291 := u3x0 h.g47.c6679 (neg2 b230) b34
  have b347 : ¬ v 347 := u3x0 h.g52.c7143 (neg2 b230) b34
  have b375 : ¬ v 375 := u3x0 h.g55.c7375 (neg2 b230) b34
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10510 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b5 : ¬ v 5 := u5x0 (d10497 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b204 : v 204 := u5x0 (d10499 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b34 : ¬ v 34 := u5x0 (d10506 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b41 : ¬ v 41 := u5x0 (d10508 v h) b3 (neg2 b17) b199 (neg2 b1)
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b58 : v 58 := u5x4 h.g35.c4434 b2 b34 (neg2 b158) (neg2 b194)
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b19 : ¬ v 19 := u9x8 (d8375 v h) (neg2 b18) (neg2 b70) b41 (neg2 b1) b57 (neg2 b17) (neg2 b225) (neg2 b163)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  exact u9x9 (d10504 v h) (neg2 b136) b19 (neg2 b204) (neg2 b163) b5 b20 (neg2 b17) (neg2 b235) (neg2 b1)

theorem d10511 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b3 : v 3 := u4x0 (d10510 v h) (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b265 : ¬ v 265 := u3x0 h.g45.c6466 (neg2 b132) b20
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g12.c1255 b8 b10 (neg2 b70) b79 b80

theorem d10512 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b3 : v 3 := u4x0 (d10510 v h) (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u4x0 (d10511 v h) (neg2 b17) b199 (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  exact u3x3 h.g48.c6797 (neg2 b305) (neg2 b127) b6

theorem d10513 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  exact u8x8 (d10453 v h) b35 b33 b345 b317 b373 (neg2 b163) b5 (neg2 b235)

theorem d10514 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 35 ∨ ¬ v 34 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 127 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 3 ∨ v 20 ∨ ¬ v 17 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b240 : ¬ v 240 := u5x4 h.g39.c5038 b20 b127 b44 (neg2 b204)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b132 : v 132 := u11x2 (d10381 v h) (neg2 b35) (neg2 b34) b240 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) b168 (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d10515 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 19 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 204 ∨ v 20 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  exact u9x9 (d9406 v h) b19 (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5

theorem d10516 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 5 ∨ ¬ v 204 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b132 : ¬ v 132 := u7x0 (d10515 v h) b19 (neg2 b163) b5 (neg2 b204) b20 (neg2 b235)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b136 : ¬ v 136 := u9x0 (d10504 v h) b19 (neg2 b204) (neg2 b163) b5 b20 (neg2 b17) (neg2 b235) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : v 35 := u5x0 (d10513 v h) b33 (neg2 b163) b5 (neg2 b235)
  have b44 : v 44 := u13x0 (d10514 v h) (neg2 b35) (neg2 b34) b306 (neg2 b18) (neg2 b163) b127 (neg2 b204) b8 (neg2 b3) b20 (neg2 b17) b2
  have b240 : v 240 := u11x3 (d10381 v h) (neg2 b35) (neg2 b34) b132 (neg2 b17) (neg2 b3) (neg2 b6) (neg2 b163) b168 (neg2 b18) (neg2 b158)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b305 : v 305 := u5x1 h.g49.c6826 (neg2 b70) b306 b307 b308
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b140 : v 140 := u2x1 h.g48.c6794 (neg2 b305)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b333 : ¬ v 333 := u3x0 h.g51.c7032 (neg2 b140) b12
  have b361 : ¬ v 361 := u3x0 h.g54.c7264 (neg2 b140) b12
  have b337 : ¬ v 337 := u3x0 h.g51.c7065 (neg2 b140) b22
  have b365 : ¬ v 365 := u3x0 h.g54.c7297 (neg2 b140) b22
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b42 : v 42 := u5x0 h.g17.c2186 b69 b46 b71 b72
  have b43 : v 43 := u5x0 h.g18.c2267 b73 b46 b75 b76
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d10517 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 34 ∨ ¬ v 18 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b189 : v 189 := u5x3 h.g35.c4439 b2 b34 b42 (neg2 b230)
  have b33 : v 33 := u7x2 (d10106 v h) (neg2 b230) (neg2 b189) b345 b317 b373 b34
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  exact u9x9 (d10509 v h) (neg2 b230) b346 b374 b290 b82 b345 b373 b289 b34

theorem d10518 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 376 ∨ v 348 ∨ v 34 ∨ v 292 ∨ v 155 ∨ ¬ v 18 ∨ ¬ v 163 ∨ ¬ v 204 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b43 : v 43 := u8x0 (d10452 v h) b349 b377 b155 b348 b376 (neg2 b235) b2
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  have b51 : ¬ v 51 := u4x3 h.g8.c708 (neg2 b42) (neg2 b43) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  exact u4x4 (d9486 v h) b51 (neg2 b163) (neg2 b235) b49

theorem d10519 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 230 ∨ ¬ v 44 ∨ v 194 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d10520 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 44 ∨ v 194 ∨ v 310 ∨ v 338 ∨ v 340 ∨ v 312 ∨ v 105 ∨ v 311 ∨ v 339 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b11 : ¬ v 11 := u7x0 (d10519 v h) b230 (neg2 b44) b194 (neg2 b3) (neg2 b7) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b14 : ¬ v 14 := u4x3 h.g0.c6 (neg2 b1) (neg2 b13) (neg2 b3)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  exact u5x5 h.g43.c5874 b14 (neg2 b144) b47 b194 b230

theorem d10521 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b7 : v 7 := u4x0 (d10477 v h) (neg2 b17) b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b3 : v 3 := u4x0 (d10510 v h) (neg2 b17) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : ¬ v 269 := u4x0 (d10511 v h) (neg2 b17) b199 (neg2 b1)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b5 : ¬ v 5 := u4x0 (d10512 v h) (neg2 b17) b199 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b136 : ¬ v 136 := u9x0 (d10504 v h) b19 (neg2 b204) (neg2 b163) b5 b20 (neg2 b17) (neg2 b235) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : ¬ v 34 := u11x0 (d10516 v h) b306 (neg2 b18) (neg2 b163) b5 (neg2 b204) (neg2 b3) (neg2 b7) (neg2 b17) (neg2 b235) (neg2 b1)
  have b41 : ¬ v 41 := u8x0 (d10517 v h) b34 (neg2 b18) (neg2 b204) b8 (neg2 b7) (neg2 b17) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b44 : v 44 := u13x0 (d10518 v h) b376 b348 b34 b292 b155 (neg2 b18) (neg2 b163) (neg2 b204) b8 (neg2 b17) (neg2 b235) b2
  have b230 : v 230 := u13x0 (d10520 v h) (neg2 b44) b194 b310 b338 b340 b312 b105 b311 b339 (neg2 b3) (neg2 b7) (neg2 b1)
  have b50 : v 50 := u5x3 h.g35.c4436 b2 b34 (neg2 b158) (neg2 b230)
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b43 : v 43 := u6x1 (d10475 v h) (neg2 b189) b41 b155 (neg2 b235) b2
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  exact u4x4 h.g8.c708 (neg2 b42) (neg2 b43) (neg2 b50) (neg2 b51)

theorem d10522 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b27 : v 27 := u5x0 h.g37.c4782 b132 (neg2 b163) b204 (neg2 b235)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b240 : v 240 := u6x2 (d10049 v h) b204 (neg2 b27) (neg2 b5) b132 (neg2 b1)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u9x1 (d10403 v h) (neg2 b20) (neg2 b240) b25 (neg2 b18) (neg2 b26) (neg2 b168) b153 b7
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u6x0 (d10074 v h) b25 b28 (neg2 b240) b7 (neg2 b168)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b36 : v 36 := u9x0 (d10098 v h) b34 b3 b306 (neg2 b20) b7 (neg2 b168) (neg2 b18) b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b41 : v 41 := u4x3 (d8039 v h) b204 b25 (neg2 b225)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d10523 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ v 4 ∨ ¬ v 7 ∨ v 204 ∨ ¬ v 5 ∨ v 305 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : ¬ v 127 := u4x1 (d10212 v h) (neg2 b269) (neg2 b5) (neg2 b1)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b11 : v 11 := u8x3 (d10276 v h) b4 b8 b36 b273 b44 b305 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  have b240 : v 240 := u5x4 h.g42.c5720 b30 b38 b168 b204
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b194 : v 194 := u5x3 h.g38.c4981 b8 (neg2 b132) b44 (neg2 b240)
  exact u5x5 (d9995 v h) b4 (neg2 b194) b305 b308 b2

theorem d10524 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 4 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b7 : v 7 := u6x0 (d10522 v h) b204 (neg2 b5) b3 b199 (neg2 b1)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : ¬ v 127 := u4x1 (d10212 v h) (neg2 b269) (neg2 b5) (neg2 b1)
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  exact u5x5 h.g42.c5722 b30 b38 b168 b204 b62

theorem d10525 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u6x0 (d10522 v h) b204 (neg2 b5) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b41 : v 41 := u7x0 (d10524 v h) b4 b204 (neg2 b5) b3 b199 (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b20 : ¬ v 20 := u9x1 (d10523 v h) (neg2 b41) b4 (neg2 b7) b204 (neg2 b5) b305 b199 (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5090 b20 b36 b44 b199
  have b11 : v 11 := u8x3 (d10276 v h) b4 b8 b36 b273 b44 b305 b2
  have b62 : ¬ v 62 := u4x3 h.g2.c188 (neg2 b7) (neg2 b11) (neg2 b60)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5740 b30 b38 b46 b204 b62

theorem d10526 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b7 : v 7 := u6x0 (d10522 v h) b204 (neg2 b5) b3 b199 (neg2 b1)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b4 : v 4 := u6x0 (d10525 v h) b204 (neg2 b5) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b35)
  have b44 : v 44 := u7x2 (d10236 v h) b33 (neg2 b132) b34 b8 b153 b2
  have b41 : v 41 := u5x1 (d10437 v h) b33 b34 b3 b2
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d10527 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 189 ∨ v 36 ∨ v 7 ∨ ¬ v 204 ∨ ¬ v 5 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b289 : ¬ v 289 := u3x0 h.g47.c6665 (neg2 b168) b36
  have b33 : v 33 := u6x1 (d9120 v h) b36 b189 (neg2 b204) (neg2 b168) b7
  have b35 : ¬ v 35 := u4x3 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b33)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u9x9 (d8894 v h) (neg2 b168) b374 b346 b318 b81 b375 b347 b319 b36

theorem d10528 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b168 : ¬ v 168 := u8x0 (d10527 v h) b189 b36 b7 (neg2 b204) (neg2 b5) (neg2 b235) (neg2 b1)
  have b35 : ¬ v 35 := u10x0 (d10158 v h) (neg2 b225) b240 (neg2 b34) (neg2 b6) b3 b132 (neg2 b5) b168 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b33 : v 33 := u6x3 (d10324 v h) b36 b35 (neg2 b225) (neg2 b204) (neg2 b163)
  exact u15x15 (d10159 v h) b4 b11 (neg2 b30) (neg2 b212) (neg2 b33) (neg2 b60) (neg2 b225) b240 (neg2 b6) b3 (neg2 b8) b132 (neg2 b5) b168 (neg2 b1)

theorem d10529 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b20 : ¬ v 20 := u8x0 (d10528 v h) (neg2 b8) (neg2 b34) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b36 : v 36 := u15x0 (d10179 v h) b367 b311 b339 (neg2 b34) b306 (neg2 b163) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b49 : ¬ v 49 := u12x7 (d9994 v h) (neg2 b6) (neg2 b36) b3 (neg2 b276) (neg2 b271) b168 b240 b7 (neg2 b5) (neg2 b34) (neg2 b1)
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b225 : v 225 := u13x2 (d10166 v h) (neg2 b212) b105 b11 (neg2 b36) (neg2 b34) b20 b3 (neg2 b8) (neg2 b271) b200 b109 b2
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  exact u13x13 (d9891 v h) (neg2 b37) (neg2 b8) (neg2 b36) b194 (neg2 b25) b168 (neg2 b41) (neg2 b244) (neg2 b50) b240 b132 (neg2 b34) b122

theorem d10530 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 240 ∨ v 20 ∨ v 43 ∨ ¬ v 204 ∨ ¬ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u5x1 (d10432 v h) b44 b43 (neg2 b204) (neg2 b235)
  exact u5x5 h.g39.c5035 b20 b127 b44 b199 (neg2 b240)

theorem d10531 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ ¬ v 127 ∨ v 189 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 271 ∨ v 20 ∨ ¬ v 8 ∨ v 43 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 204 ∨ v 3 ∨ v 153 ∨ v 306 ∨ ¬ v 163 ∨ v 105 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b225 : ¬ v 225 := u11x0 (d10162 v h) b11 b4 b306 (neg2 b36) (neg2 b163) (neg2 b127) b3 (neg2 b8) (neg2 b204) b2
  have b212 : ¬ v 212 := u13x0 (d10166 v h) b105 b225 b11 (neg2 b36) (neg2 b34) b20 b3 (neg2 b8) (neg2 b271) b200 b109 b2
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b46 : ¬ v 46 := u4x3 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b194 : v 194 := u9x3 (d9913 v h) b46 b189 (neg2 b248) b11 (neg2 b36) b225 (neg2 b8) b122
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b293 : ¬ v 293 := u3x0 h.g47.c6696 (neg2 b194) b42
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d10532 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 189 ∨ ¬ v 44 ∨ ¬ v 240 ∨ ¬ v 36 ∨ ¬ v 271 ∨ v 20 ∨ ¬ v 8 ∨ v 43 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 3 ∨ v 153 ∨ v 306 ∨ ¬ v 163 ∨ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b282 : ¬ v 282 := u2x0 h.g46.c6603 b172
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b11 : v 11 := u19x0 (d10531 v h) (neg2 b127) b189 (neg2 b44) (neg2 b36) (neg2 b271) b20 (neg2 b8) b43 (neg2 b34) b7 (neg2 b204) b3 b153 b306 (neg2 b163) b105 (neg2 b235) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b19 : v 19 := u12x0 (d10172 v h) b282 (neg2 b240) b310 b35 (neg2 b163) b283 b367 b311 b339 b20 (neg2 b127)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b21 : ¬ v 21 := u4x3 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b19)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b68 : v 68 := u5x4 h.g12.c1331 b17 b21 b66 (neg2 b75)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d10533 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 127 ∨ v 189 ∨ ¬ v 44 ∨ v 373 ∨ v 345 ∨ ¬ v 36 ∨ ¬ v 271 ∨ v 20 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 7 ∨ v 3 ∨ v 153 ∨ v 306 ∨ ¬ v 18 ∨ v 105 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b200 : ¬ v 200 := u2x0 (d7955 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b225 : ¬ v 225 := u11x0 (d10180 v h) b11 b373 b345 b4 (neg2 b36) (neg2 b44) b306 b3 (neg2 b8) b2
  have b212 : ¬ v 212 := u13x0 (d10166 v h) b105 b225 b11 (neg2 b36) (neg2 b34) b20 b3 (neg2 b8) (neg2 b271) b200 b109 b2
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : ¬ v 248 := u5x4 h.g42.c5604 b22 b127 b46 b199
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d10534 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b20 : ¬ v 20 := u8x0 (d10528 v h) (neg2 b8) (neg2 b34) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b36 : v 36 := u15x0 (d10179 v h) b367 b311 b339 (neg2 b34) b306 (neg2 b163) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b18) (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b240 : v 240 := u9x0 (d10529 v h) (neg2 b8) (neg2 b41) (neg2 b34) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b44 : v 44 := u7x0 (d10530 v h) (neg2 b240) b20 b43 (neg2 b204) (neg2 b235) b199
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b127 : ¬ v 127 := u20x0 (d10532 v h) b189 (neg2 b44) (neg2 b240) (neg2 b36) (neg2 b271) b20 (neg2 b8) b43 (neg2 b34) b7 (neg2 b204) (neg2 b5) b3 b153 b306 (neg2 b163) b17 (neg2 b235) b2
  have b11 : v 11 := u19x0 (d10533 v h) b127 b189 (neg2 b44) b373 b345 (neg2 b36) (neg2 b271) b20 (neg2 b8) (neg2 b34) b7 b3 b153 b306 (neg2 b18) b105 b199 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : ¬ v 88 := u3x1 h.g24.c3346 (neg2 b135) b45
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d10535 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u5x2 (d10444 v h) b8 b306 (neg2 b204) b3
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d10536 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 4 ∨ v 168 ∨ v 41 ∨ v 132 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  exact u6x6 (d10281 v h) b4 b11 b273 b41 b3 b2

theorem d10537 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u6x0 (d10535 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : ¬ v 20 := u8x0 (d10528 v h) (neg2 b8) (neg2 b34) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b41 : ¬ v 41 := u8x1 (d10534 v h) (neg2 b8) (neg2 b34) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b240 : v 240 := u9x0 (d10536 v h) b4 b168 b41 b132 (neg2 b5) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b189 : ¬ v 189 := u6x0 (d10475 v h) b43 b41 b155 (neg2 b235) b2
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b127 : ¬ v 127 := u20x0 (d10532 v h) b189 (neg2 b44) (neg2 b240) (neg2 b36) (neg2 b271) b20 (neg2 b8) b43 (neg2 b34) b7 (neg2 b204) (neg2 b5) b3 b153 b306 (neg2 b163) b17 (neg2 b235) b2
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b11 : v 11 := u19x0 (d10533 v h) b127 b189 (neg2 b44) b373 b345 (neg2 b36) (neg2 b271) b20 (neg2 b8) (neg2 b34) b7 b3 b153 b306 (neg2 b18) b105 b199 b2
  have b133 : ¬ v 133 := u3x0 h.g24.c3327 (neg2 b70) b10
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b134 : ¬ v 134 := u2x0 h.g24.c3333 b83
  have b161 : ¬ v 161 := u2x0 h.g26.c3507 b87
  have b135 : v 135 := u4x3 h.g24.c3349 (neg2 b136) b133 b134
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b84 : v 84 := u2x1 h.g24.c3341 (neg2 b135)
  exact u3x3 h.g26.c3520 (neg2 b162) (neg2 b84) b35

theorem d10539 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 349 ∨ v 377 ∨ v 155 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  exact u8x8 (d10452 v h) b43 b349 b377 b155 b348 b376 (neg2 b235) b2

theorem d10540 (v : Nat → Prop) (h : Inputs v) : v 273 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 43 ∨ v 275 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 266 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b273 : ¬ v 273 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  exact u13x13 (d10050 v h) b273 b306 (neg2 b20) (neg2 b163) b43 b230 b3 b240 (neg2 b5) b7 (neg2 b168) (neg2 b18) (neg2 b1)

theorem d10541 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 136 ∨ v 155 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 204 ∨ ¬ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  exact u8x8 (d10539 v h) (neg2 b136) b349 b377 b155 b43 (neg2 b41) (neg2 b235) (neg2 b1)

theorem d10542 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 319 ∨ v 375 ∨ v 347 ∨ v 155 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b44 : v 44 := u8x0 (d10541 v h) (neg2 b136) b155 b43 (neg2 b41) (neg2 b204) (neg2 b235) (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4439 b2 b34 b42 b189
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d10543 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b34 : ¬ v 34 := u6x0 (d10537 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b8 : v 8 := u6x0 (d10535 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b136 : ¬ v 136 := u13x0 (d10542 v h) b319 b375 b347 b155 (neg2 b36) (neg2 b20) (neg2 b41) b34 (neg2 b204) (neg2 b5) b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b168 : ¬ v 168 := u10x1 (d10540 v h) b273 (neg2 b20) b43 b275 b7 (neg2 b5) b3 (neg2 b266) (neg2 b1)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g16.c1942 b35 b73 b38 b75 b76

theorem d10544 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 4 ∨ v 20 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b8 : v 8 := u6x0 (d10535 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b34 : ¬ v 34 := u6x0 (d10537 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b36 : v 36 := u11x0 (d10185 v h) b34 b306 (neg2 b6) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b307 : v 307 := u5x2 (d10312 v h) b11 (neg2 b276) b306 (neg2 b70)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b44 : ¬ v 44 := u11x6 (d10180 v h) (neg2 b225) b11 b373 b345 b4 (neg2 b36) b306 b3 (neg2 b8) b2
  have b127 : ¬ v 127 := u11x6 (d10162 v h) (neg2 b225) b11 b4 b306 (neg2 b36) (neg2 b163) b3 (neg2 b8) (neg2 b204) b2
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b62 : ¬ v 62 := u4x3 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b60)
  exact u5x5 h.g41.c5482 b11 b38 b153 (neg2 b212) b62

theorem d10545 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b8 : v 8 := u6x0 (d10535 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b20 : ¬ v 20 := u7x0 (d10543 v h) (neg2 b41) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b34 : ¬ v 34 := u6x0 (d10537 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b36 : v 36 := u11x0 (d10185 v h) b34 b306 (neg2 b6) b3 (neg2 b8) (neg2 b271) b7 (neg2 b5) b168 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b276 : ¬ v 276 := u8x0 (d10544 v h) b4 b20 b7 (neg2 b5) b3 b199 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b44 : v 44 := u8x0 (d10541 v h) (neg2 b136) b155 b43 (neg2 b41) (neg2 b204) (neg2 b235) (neg2 b1)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b194 : ¬ v 194 := u5x0 (d10235 v h) b33 b34 b153 b2
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  exact u5x5 h.g40.c5224 b10 (neg2 b136) b45 b194 b230

theorem d10546 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b20 : ¬ v 20 := u7x0 (d10543 v h) (neg2 b41) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b4 : v 4 := u7x0 (d10545 v h) (neg2 b41) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b74 : v 74 := u13x7 (d10417 v h) b20 b365 b337 b281 b282 b338 b366 b43 (neg2 b204) b368 b340 b284
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d10547 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b8 : v 8 := u6x0 (d10535 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10537 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d10546 v h) b7 (neg2 b5) b3 b199 (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b168 : ¬ v 168 := u7x4 (d10058 v h) (neg2 b266) b307 (neg2 b230) b3 (neg2 b18) (neg2 b262)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b44 : ¬ v 44 := u4x3 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42)
  have b240 : v 240 := u7x2 (d10422 v h) (neg2 b136) b168 (neg2 b5) b132 b199 (neg2 b1)
  exact u5x5 (d8963 v h) (neg2 b204) (neg2 b240) b41 b44 b292

theorem d10548 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 289 ∨ v 373 ∨ v 345 ∨ v 317 ∨ v 319 ∨ v 375 ∨ v 347 ∨ v 291 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10549 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 308 ∨ ¬ v 7 ∨ ¬ v 204 ∨ ¬ v 5 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b60)
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b36 : v 36 := u10x0 (d10548 v h) b289 b373 b345 b317 b319 b375 b347 b291 (neg2 b204)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b74 : v 74 := u13x7 (d10417 v h) b20 b365 b337 b281 b282 b338 b366 b43 (neg2 b204) b368 b340 b284
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d10550 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 327 ∨ v 299 ∨ v 383 ∨ v 355 ∨ v 60 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b298 : ¬ v 298 := u3x0 h.g48.c6740 (neg2 b132) b60
  have b326 : ¬ v 326 := u3x0 h.g50.c6972 (neg2 b132) b60
  exact u9x9 (d10226 v h) (neg2 b132) b299 b383 b327 b355 b60 b326 b298 (neg2 b204)

theorem d10551 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 4 ∨ ¬ v 44 ∨ v 41 ∨ ¬ v 204 ∨ v 3 ∨ ¬ v 18 ∨ ¬ v 163 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b34 : v 34 := u5x1 (d10288 v h) b42 b41 b3 b2
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  exact u10x10 (d10548 v h) b36 b289 b373 b345 b317 b319 b375 b347 b291 (neg2 b204)

theorem d10552 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b204 : v 204 := u5x0 (d10526 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b7 : v 7 := u5x0 (d10547 v h) (neg2 b5) b3 b199 (neg2 b1)
  have b8 : ¬ v 8 := u5x0 (d8930 v h) (neg2 b163) (neg2 b7) (neg2 b5) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u5x2 (d10444 v h) b8 b306 (neg2 b204) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b41 : ¬ v 41 := u7x0 (d10549 v h) (neg2 b308) (neg2 b7) (neg2 b204) (neg2 b5) b199 (neg2 b1)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b44 : v 44 := u5x2 h.g38.c4958 b8 b122 (neg2 b204) b60
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b132 : ¬ v 132 := u7x0 (d10550 v h) b327 b299 b383 b355 b60 (neg2 b204)
  have b136 : ¬ v 136 := u7x0 (d10422 v h) b168 b240 (neg2 b5) b132 b199 (neg2 b1)
  have b11 : ¬ v 11 := u6x1 (d10171 v h) b240 (neg2 b1) b132 (neg2 b5) b168
  have b4 : v 4 := u9x1 (d10536 v h) b240 b168 b41 b132 (neg2 b5) b3 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : ¬ v 276 := u5x1 (d10312 v h) b11 b307 b306 (neg2 b70)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b20 : ¬ v 20 := u10x0 (d10551 v h) (neg2 b4) (neg2 b44) b41 (neg2 b204) b3 (neg2 b18) (neg2 b163) (neg2 b235) b2
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u13x13 (d10417 v h) b20 b365 b337 b281 b282 b338 b366 b74 b43 (neg2 b204) b368 b340 b284

theorem d10553 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 204 ∨ v 5 ∨ v 3 ∨ ¬ v 266 ∨ v 17 ∨ ¬ v 235 ∨ v 272 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b27 : v 27 := u5x0 h.g37.c4782 b132 (neg2 b163) b204 (neg2 b235)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  exact u9x9 (d10098 v h) b36 b34 b3 b306 (neg2 b20) b7 (neg2 b168) (neg2 b18) b2

theorem d10554 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 34 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 368 ∨ v 340 ∨ v 312 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 7 ∨ v 5 ∨ v 3 ∨ v 153 ∨ v 306 ∨ ¬ v 18 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b225 : v 225 := u5x4 h.g39.c5155 b9 b37 b153 (neg2 b208)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6819 (neg2 b308) (neg2 b225) b3

theorem d10555 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 163 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

end Cached8101.EightSquare
