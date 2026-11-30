import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup04

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9190 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 11 ∨ ¬ v 57 ∨ v 189 ∨ ¬ v 204 ∨ v 266 ∨ ¬ v 168 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b127 : ¬ v 127 := u9x0 (d9189 v h) b94 b300 b356 b384 b299 b383 b355 b59
  have b18 : v 18 := u5x0 h.g35.c4464 b127 (neg2 b158) b50 b58
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b36 : ¬ v 36 := u16x1 (d9188 v h) (neg2 b18) (neg2 b8) (neg2 b20) (neg2 b199) b17 b11 (neg2 b57) (neg2 b204) (neg2 b168) (neg2 b43) (neg2 b49) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9191 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 298 ∨ v 354 ∨ v 382 ∨ v 326 ∨ v 299 ∨ v 327 ∨ v 383 ∨ v 355 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : ¬ v 60 := fun z => rejected (Or.inl z)
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : ¬ v 299 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b94 : v 94 := u9x1 (d9113 v h) (neg2 b204) b299 b383 b355 b354 b382 b298 b60
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d9192 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b49 : v 49 := u6x0 (d9164 v h) (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b168 : v 168 := u5x2 h.g37.c4778 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b57 : v 57 := u6x0 (d9180 v h) (neg2 b158) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b11 : ¬ v 11 := u6x0 (d9187 v h) (neg2 b49) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b17 : v 17 := u14x0 (d9190 v h) b11 (neg2 b57) b189 (neg2 b204) b266 (neg2 b168) (neg2 b43) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b3 : ¬ v 3 := u4x0 h.g4.c339 (neg2 b8) (neg2 b57) (neg2 b60)
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b94 : v 94 := u9x1 (d9189 v h) (neg2 b127) b300 b356 b384 b299 b383 b355 b59
  exact u4x4 h.g50.c6992 (neg2 b94) b326 b327 b328

theorem d9193 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 335 ∨ v 307 ∨ v 363 ∨ ¬ v 60 ∨ v 58 ∨ ¬ v 37 ∨ ¬ v 244 ∨ ¬ v 20 ∨ ¬ v 41 ∨ v 334 ∨ v 306 ∨ v 362 ∨ v 199 ∨ v 305 ∨ v 361 ∨ v 333 ∨ v 127 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g20.c2872 b58 b61 b70 b71 b72

theorem d9194 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b158 : ¬ v 158 := u5x0 (d9192 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : v 51 := u5x3 h.g37.c4787 b27 b132 (neg2 b163) b240
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b271 : v 271 := u7x3 (d8945 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b9 : ¬ v 9 := u6x0 (d9160 v h) (neg2 b41) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : v 204 := u5x3 h.g37.c4781 b27 b132 (neg2 b163) b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b199 : ¬ v 199 := u7x2 (d8984 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b18 : v 18 := u5x0 (d8903 v h) b58 (neg2 b266) b199 b42
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b8 : ¬ v 8 := u4x1 h.g4.c339 (neg2 b3) (neg2 b57) (neg2 b60)
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b36 : ¬ v 36 := u19x0 (d9193 v h) b335 b307 b363 (neg2 b60) b58 (neg2 b37) (neg2 b244) (neg2 b20) (neg2 b41) b334 b306 b362 b199 b305 b361 b333 b127 (neg2 b3)
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9195 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 113 ∨ v 44 ∨ v 17 ∨ ¬ v 41 ∨ v 25 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d9082 v h) b77 b78 b44 (neg2 b41) b7 (neg2 b1)
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b74 : v 74 := u5x2 h.g14.c1684 b27 b73 (neg2 b79) (neg2 b80)
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  exact u3x3 h.g23.c3204 (neg2 b114) (neg2 b74) b17

theorem d9196 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b158 : ¬ v 158 := u5x0 (d9192 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : v 51 := u5x3 h.g37.c4787 b27 b132 (neg2 b163) b240
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9197 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 78 ∨ v 17 ∨ ¬ v 60 ∨ ¬ v 37 ∨ ¬ v 20 ∨ ¬ v 41 ∨ v 199 ∨ v 127 ∨ v 25 ∨ v 27 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c691 (neg2 b36) (neg2 b37) (neg2 b60)
  have b45 : v 45 := u5x2 h.g40.c5280 b21 b127 b199 b61
  have b33 : ¬ v 33 := u4x0 h.g7.c620 (neg2 b37) (neg2 b41) (neg2 b45)
  have b44 : ¬ v 44 := u4x2 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b45)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : v 113 := u9x1 (d9195 v h) b78 b44 b17 (neg2 b41) b25 b27 b7 (neg2 b1)
  exact u2x2 h.g23.c3193 (neg2 b113) b81

theorem d9198 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 316 ∨ ¬ v 60 ∨ ¬ v 37 ∨ ¬ v 20 ∨ ¬ v 168 ∨ ¬ v 41 ∨ v 189 ∨ v 314 ∨ ¬ v 204 ∨ v 199 ∨ v 127 ∨ v 27 ∨ ¬ v 26 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b36 : ¬ v 36 := u13x0 (d9197 v h) b78 b17 (neg2 b60) (neg2 b37) (neg2 b20) (neg2 b41) b199 b127 b25 b27 b7 (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9199 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b26 : v 26 := u5x0 (d9142 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b158 : ¬ v 158 := u5x0 (d9192 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b199 : ¬ v 199 := u7x2 (d8984 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : v 271 := u7x3 (d8945 v h) (neg2 b26) b272 (neg2 b163) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u5x3 h.g37.c4787 b27 b132 (neg2 b163) b240
  have b204 : v 204 := u5x3 h.g37.c4781 b27 b132 (neg2 b163) b240
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b153 : ¬ v 153 := u4x2 (d8035 v h) b25 b240 b49
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b9 : ¬ v 9 := u6x0 (d9160 v h) (neg2 b41) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b57 : ¬ v 57 := u5x0 (d9194 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b11 : ¬ v 11 := u5x0 (d9196 v h) b240 (neg2 b5) (neg2 b2) (neg2 b1)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b18 : ¬ v 18 := u17x0 (d9198 v h) b316 (neg2 b60) (neg2 b37) (neg2 b20) (neg2 b168) (neg2 b41) b189 b314 (neg2 b204) b199 b127 b27 (neg2 b26) b7 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4500 b18 (neg2 b122) b42 b50
  have b235 : v 235 := u5x4 h.g35.c4471 b18 b127 b42 b50
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9200 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 57 ∨ v 29 ∨ ¬ v 9 ∨ v 27 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b43 : v 43 := u5x2 h.g37.c4798 b27 b132 b51 b59
  have b45 : v 45 := u5x2 h.g41.c5367 b29 b132 b53 b61
  exact u4x4 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43) (neg2 b45)

theorem d9201 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 52 ∨ v 49 ∨ v 61 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 136 ∨ v 41 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b6 : ¬ v 6 := u4x0 h.g3.c322 (neg2 b8) (neg2 b51) (neg2 b52)
  have b163 : v 163 := u5x2 h.g40.c5295 b21 (neg2 b136) b53 b61
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d9202 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ ¬ v 204 ∨ ¬ v 168 ∨ v 25 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9203 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 34 ∨ v 42 ∨ v 29 ∨ ¬ v 262 ∨ ¬ v 136 ∨ ¬ v 168 ∨ v 41 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b49 : ¬ v 49 := u8x0 (d9200 v h) (neg2 b57) b29 (neg2 b9) b27 b132 (neg2 b5) (neg2 b1)
  have b18 : v 18 := u5x0 h.g35.c4527 b34 b42 b50 b58
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  exact u11x11 (d9201 v h) (neg2 b18) (neg2 b52) b49 b61 (neg2 b8) (neg2 b262) (neg2 b136) b41 (neg2 b5) (neg2 b2) (neg2 b1)

theorem d9204 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 168 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b28 : v 28 := u6x0 (d9202 v h) (neg2 b204) (neg2 b168) b25 (neg2 b240) b7
  have b42 : ¬ v 42 := u4x2 h.g6.c541 (neg2 b26) (neg2 b28) (neg2 b44)
  have b34 : ¬ v 34 := u4x2 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b36)
  have b57 : ¬ v 57 := u12x0 (d9203 v h) b34 b42 b29 (neg2 b262) (neg2 b136) (neg2 b168) b41 b27 (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x3 (d8046 v h) b25 b57 b41
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b58 : ¬ v 58 := u4x2 h.g7.c597 (neg2 b26) (neg2 b28) (neg2 b60)
  have b18 : v 18 := u5x0 h.g35.c4527 b34 b42 b50 b58
  have b266 : v 266 := u13x4 (d9167 v h) (neg2 b18) (neg2 b36) b57 (neg2 b204) b41 (neg2 b168) (neg2 b49) (neg2 b158) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  exact u3x3 h.g45.c6474 (neg2 b266) (neg2 b168) b20

theorem d9205 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 51 ∨ v 266 ∨ ¬ v 168 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d9206 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 168 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u7x0 (d9204 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b57 : v 57 := u5x4 h.g34.c4304 b25 b132 b41 b204
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b163 : ¬ v 163 := u5x2 h.g37.c4783 b27 b132 b204 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b43 : v 43 := u5x2 h.g37.c4792 b27 b132 b204 b59
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b18 : ¬ v 18 := u8x0 (d9205 v h) b51 b266 (neg2 b168) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b52 : v 52 := u9x4 (d8987 v h) (neg2 b127) (neg2 b240) b90 b51 b50 b295 (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b60 : ¬ v 60 := u4x3 h.g9.c759 (neg2 b49) (neg2 b52) (neg2 b57)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b299 : ¬ v 299 := u3x0 h.g48.c6748 (neg2 b168) b60
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b194 : v 194 := u5x3 h.g33.c4140 b3 b122 b41 b230
  have b356 : ¬ v 356 := u3x0 h.g53.c7218 (neg2 b194) b58
  have b384 : ¬ v 384 := u3x0 h.g56.c7450 (neg2 b194) b58
  have b300 : ¬ v 300 := u3x0 h.g48.c6754 (neg2 b194) b58
  have b328 : ¬ v 328 := u3x0 h.g50.c6986 (neg2 b194) b58
  have b93 : v 93 := u9x5 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b356 b328 b384
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d9207 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 168 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u7x0 (d9206 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u7x0 (d9204 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b57 : v 57 := u5x4 h.g34.c4304 b25 b132 b41 b204
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b163 : ¬ v 163 := u5x2 h.g37.c4783 b27 b132 b204 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b51 : v 51 := u8x1 (d9205 v h) (neg2 b18) b266 (neg2 b168) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  have b35 : ¬ v 35 := u4x0 h.g7.c658 (neg2 b36) (neg2 b51) (neg2 b52)
  have b34 : ¬ v 34 := u4x2 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b36)
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d9208 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 208 ∨ v 153 ∨ ¬ v 34 ∨ v 225 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b343 : v 343 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : ¬ v 189 := u3x1 h.g52.c7109 (neg2 b343) b25
  have b29 : v 29 := u3x2 h.g52.c7113 (neg2 b343) (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9210 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 28 ∨ ¬ v 168 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 27 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9211 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 324 ∨ v 352 ∨ v 296 ∨ v 380 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 295 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b325 : ¬ v 325 := u3x0 h.g50.c6961 (neg2 b230) b50
  have b90 : v 90 := u9x4 (d8432 v h) (neg2 b230) b379 b295 b351 b50 b352 b296 b380
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d9212 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 60 ∨ ¬ v 34 ∨ v 266 ∨ ¬ v 57 ∨ v 225 ∨ v 271 ∨ ¬ v 168 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b199 : ¬ v 199 := u9x0 (d9210 v h) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b343 : ¬ v 343 := u8x0 (d9208 v h) (neg2 b208) b153 (neg2 b34) b225 b25 (neg2 b26) (neg2 b2)
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : v 78 := u7x2 (d9184 v h) b79 b60 (neg2 b57) b77 b7 (neg2 b1)
  have b315 : v 315 := u5x3 h.g49.c6892 (neg2 b78) b313 b314 b316
  have b189 : ¬ v 189 := u3x1 h.g49.c6877 (neg2 b315) b25
  have b29 : v 29 := u3x2 h.g49.c6881 (neg2 b315) (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9213 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u7x0 (d9204 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b225 : ¬ v 225 := u5x4 h.g34.c4303 b25 b132 b41 b204
  have b57 : v 57 := u5x4 h.g34.c4304 b25 b132 b41 b204
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b43 : v 43 := u5x2 h.g37.c4792 b27 b132 b204 b59
  have b163 : ¬ v 163 := u5x2 h.g37.c4783 b27 b132 b204 b59
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b49 : ¬ v 49 := u7x0 (d9206 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b18 : ¬ v 18 := u7x0 (d9207 v h) (neg2 b168) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u5x1 h.g35.c4527 b18 b42 b50 b58
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b3 : v 3 := u4x1 (d7990 v h) b230 b49 b41
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b28 : v 28 := u12x0 (d9212 v h) b60 (neg2 b34) b266 (neg2 b57) b225 b271 (neg2 b168) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b34)
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9214 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 18 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b168 : ¬ v 168 := u6x0 (d9213 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : ¬ v 235 := u5x4 h.g37.c4779 b27 b132 b168 b51
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b204 : v 204 := u5x3 h.g34.c4304 b25 b132 b41 b57
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b43 : ¬ v 43 := u4x0 h.g8.c742 (neg2 b44) (neg2 b59) (neg2 b60)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b230 : ¬ v 230 := u8x0 (d9093 v h) b43 b42 b376 b348 b320 b85 (neg2 b199)
  have b35 : v 35 := u5x1 h.g37.c4769 b6 b43 b51 b230
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b153 : v 153 := u5x2 h.g38.c4912 b7 b36 (neg2 b204) (neg2 b240)
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9215 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u6x0 (d9213 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b51 : v 51 := u7x0 (d9214 v h) (neg2 b18) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b204 : v 204 := u5x3 h.g37.c4773 b27 b132 b168 (neg2 b235)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b199 : ¬ v 199 := u5x3 h.g37.c4776 b27 b132 b168 (neg2 b235)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g14.c1680 b27 b73 b74 b75 b76

theorem d9216 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 204 ∨ ¬ v 59 ∨ v 51 ∨ v 18 ∨ v 270 ∨ v 41 ∨ v 27 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b127 : v 127 := u5x1 h.g35.c4464 b18 (neg2 b158) b50 b58
  have b34 : v 34 := u5x1 h.g35.c4518 b18 (neg2 b158) b50 b58
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b43 : ¬ v 43 := u4x0 h.g8.c742 (neg2 b44) (neg2 b59) (neg2 b60)
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  exact u5x5 h.g37.c4766 b6 b35 b43 (neg2 b199) b230

theorem d9217 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 17 ∨ ¬ v 204 ∨ v 58 ∨ ¬ v 49 ∨ v 18 ∨ ¬ v 240 ∨ v 50 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b127 : v 127 := u5x1 h.g35.c4464 b18 (neg2 b158) b50 b58
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b52 : v 52 := u9x4 (d8987 v h) (neg2 b127) (neg2 b240) b90 b51 b50 b295 (neg2 b5) (neg2 b1)
  have b281 : ¬ v 281 := u3x0 h.g46.c6598 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b20 : ¬ v 20 := u4x1 h.g5.c451 (neg2 b17) (neg2 b49) (neg2 b52)
  exact u12x12 (d9117 v h) (neg2 b204) b20 (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 b51

theorem d9218 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u6x0 (d9215 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u6x0 (d9213 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b204 : v 204 := u5x3 h.g34.c4304 b25 b132 b41 b57
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b199 : ¬ v 199 := u11x0 (d9216 v h) (neg2 b204) (neg2 b59) b51 b18 b270 b41 b27 (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : v 17 := u4x2 (d8013 v h) b41 b57 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b158 : ¬ v 158 := u10x0 (d9217 v h) (neg2 b17) (neg2 b204) b58 (neg2 b49) b18 (neg2 b240) b50 (neg2 b5) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b266 : v 266 := u3x2 (d7543 v h) (neg2 b271) b262
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b42 : v 42 := u5x4 (d8903 v h) b18 b58 (neg2 b266) b199
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  exact u4x4 h.g6.c541 (neg2 b26) (neg2 b28) (neg2 b42) (neg2 b44)

theorem d9219 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ ¬ v 44 ∨ v 267 ∨ ¬ v 204 ∨ v 58 ∨ v 18 ∨ v 270 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b42 : v 42 := u8x4 (d9068 v h) b267 b58 b270 b27 b18 b265 b269
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9220 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b168 : ¬ v 168 := u6x0 (d9213 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b18 : ¬ v 18 := u6x0 (d9215 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u6x0 (d9218 v h) b41 (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u5x4 h.g34.c4310 b25 b132 b41 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : ¬ v 199 := u5x3 h.g37.c4777 b27 b132 b168 b59
  have b204 : v 204 := u5x3 h.g37.c4774 b27 b132 b168 b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b44 : v 44 := u5x3 (d8963 v h) (neg2 b204) (neg2 b240) b41 b292
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b265 : v 265 := u14x0 (d9219 v h) (neg2 b44) b267 (neg2 b204) b58 b18 b270 b369 b341 b313 b27 (neg2 b26) (neg2 b240) b7
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b266 : ¬ v 266 := u2x1 h.g56.c7511 (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b262 : v 262 := u3x1 (d7543 v h) (neg2 b271) b266
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b20 : ¬ v 20 := u4x1 h.g5.c479 (neg2 b17) (neg2 b57) (neg2 b60)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g14.c1680 b27 b73 b74 b75 b76

theorem d9221 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 25 ∨ v 27 ∨ ¬ v 26 ∨ ¬ v 240 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : ¬ v 204 := u6x1 (d9202 v h) b28 (neg2 b168) b25 (neg2 b240) b7
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d9222 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b266 : ¬ v 266 := u8x0 (d9221 v h) (neg2 b168) (neg2 b18) b25 b27 (neg2 b26) (neg2 b240) b7
  have b51 : v 51 := u8x1 (d9205 v h) (neg2 b18) b266 (neg2 b168) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b235 : ¬ v 235 := u5x4 h.g37.c4794 b27 b132 b43 (neg2 b199)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b6 : ¬ v 6 := u4x0 h.g3.c322 (neg2 b8) (neg2 b51) (neg2 b52)
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d9223 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 374 ∨ v 346 ∨ v 290 ∨ v 318 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b291 : ¬ v 291 := u3x0 h.g47.c6679 (neg2 b230) b34
  have b347 : ¬ v 347 := u3x0 h.g52.c7143 (neg2 b230) b34
  have b375 : ¬ v 375 := u3x0 h.g55.c7375 (neg2 b230) b34
  have b319 : ¬ v 319 := u3x0 h.g50.c6911 (neg2 b230) b34
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d9224 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 158 ∨ ¬ v 204 ∨ ¬ v 59 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g4.c350 (neg2 b6) (neg2 b59) (neg2 b60)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b102 : v 102 := u2x1 (d7933 v h) b101
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d9225 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 6 ∨ ¬ v 60 ∨ ¬ v 158 ∨ ¬ v 20 ∨ ¬ v 199 ∨ ¬ v 59 ∨ v 51 ∨ ¬ v 18 ∨ v 43 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : ¬ v 35 := u4x0 h.g8.c686 (neg2 b36) (neg2 b59) (neg2 b60)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b230 : v 230 := u5x4 h.g37.c4769 b6 b35 b43 b51
  exact u9x9 (d9223 v h) (neg2 b230) b374 b346 b290 b318 b34 (neg2 b158) (neg2 b2) (neg2 b1)

theorem d9226 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 51 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : ¬ v 168 := u6x0 (d9222 v h) (neg2 b18) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b6 : ¬ v 6 := u7x0 (d9224 v h) (neg2 b158) (neg2 b204) (neg2 b59) (neg2 b5) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u12x0 (d9225 v h) b6 (neg2 b60) (neg2 b158) (neg2 b20) (neg2 b199) (neg2 b59) b51 (neg2 b18) b43 (neg2 b2) (neg2 b1)
  have b153 : v 153 := u5x2 h.g38.c4912 b7 b36 (neg2 b204) (neg2 b240)
  have b370 : ¬ v 370 := u3x0 h.g54.c7333 (neg2 b153) b25
  have b314 : ¬ v 314 := u3x0 h.g49.c6869 (neg2 b153) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7101 (neg2 b153) b25
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9227 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u6x0 (d9222 v h) (neg2 b18) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : ¬ v 235 := u5x4 h.g37.c4779 b27 b132 b168 b51
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b199 : ¬ v 199 := u7x0 (d9226 v h) b51 (neg2 b18) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u4x1 (d7993 v h) b235 b199 b17
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b20 : v 20 := u12x1 (d9117 v h) (neg2 b204) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 b51
  exact u4x4 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26) (neg2 b28)

theorem d9228 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b168 : ¬ v 168 := u6x0 (d9222 v h) (neg2 b18) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u6x0 (d9227 v h) (neg2 b18) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b199 : ¬ v 199 := u5x3 h.g37.c4777 b27 b132 b168 b59
  have b204 : v 204 := u5x3 h.g37.c4774 b27 b132 b168 b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g14.c1680 b27 b73 b74 b75 b76

theorem d9229 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 114 ∨ v 44 ∨ v 113 ∨ ¬ v 41 ∨ v 25 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d9082 v h) b77 b78 b44 (neg2 b41) b7 (neg2 b1)
  have b80 : v 80 := u7x0 (d9065 v h) b78 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d9230 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : ¬ v 18 := u5x0 (d9228 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b33 : ¬ v 33 := u8x2 (d8779 v h) (neg2 b49) (neg2 b41) b27 b18 (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b59 : v 59 := u5x4 h.g37.c4798 b27 b132 b43 b51
  have b235 : ¬ v 235 := u5x4 h.g37.c4797 b27 b132 b43 b51
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b127 : v 127 := u7x6 (d8425 v h) (neg2 b2) (neg2 b1) (neg2 b41) b18 (neg2 b49) b235
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b52 : v 52 := u9x4 (d8987 v h) (neg2 b127) (neg2 b240) b90 b51 b50 b295 (neg2 b5) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b44 : ¬ v 44 := u4x1 h.g8.c703 (neg2 b41) (neg2 b49) (neg2 b52)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : ¬ v 199 := u8x0 (d8994 v h) b376 b320 b348 (neg2 b240) b44 b43 b292
  have b204 : ¬ v 204 := u7x1 (d9105 v h) b44 b320 b348 b376 b292 (neg2 b240)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b168 : v 168 := u4x0 (d8022 v h) b204 b25 b57
  have b153 : ¬ v 153 := u5x2 h.g34.c4295 b25 b132 b204 b57
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b163 : ¬ v 163 := u7x2 (d8945 v h) (neg2 b26) b272 b271 (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b78 : v 78 := u8x0 (d9229 v h) b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b315 : v 315 := u5x3 h.g49.c6892 (neg2 b78) b313 b314 b316
  have b212 : v 212 := u2x1 h.g49.c6876 (neg2 b315)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9231 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 168 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : ¬ v 18 := u5x0 (d9228 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b28 : v 28 := u6x0 (d9202 v h) (neg2 b204) (neg2 b168) b25 (neg2 b240) b7
  have b34 : ¬ v 34 := u4x2 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b36)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g7.c597 (neg2 b26) (neg2 b28) (neg2 b58)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d9232 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 189 ∨ v 225 ∨ v 153 ∨ ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9233 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d9230 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u5x0 (d9228 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b204 : ¬ v 204 := u6x0 (d9231 v h) (neg2 b168) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x4 h.g37.c4791 b27 b132 b43 b204
  have b59 : v 59 := u5x4 h.g37.c4792 b27 b132 b43 b204
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b34 : v 34 := u5x1 h.g35.c4525 b18 b42 b50 b235
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b153 : ¬ v 153 := u4x3 (d8037 v h) b25 b57 b49
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b36 : v 36 := u5x1 h.g38.c4917 b7 (neg2 b168) b189 b225
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b199 : ¬ v 199 := u9x0 (d9210 v h) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b343 : ¬ v 343 := u8x0 (d9208 v h) (neg2 b208) b153 (neg2 b34) b225 b25 (neg2 b26) (neg2 b2)
  have b29 : ¬ v 29 := u7x0 (d9232 v h) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9234 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b41 : v 41 := u5x0 (d9220 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b18 : ¬ v 18 := u5x0 (d9228 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u5x0 (d9230 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x0 (d9233 v h) (neg2 b26) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : v 204 := u5x3 h.g37.c4774 b27 b132 b168 b59
  have b122 : ¬ v 122 := u5x1 h.g35.c4500 b18 b42 b50 b58
  have b127 : v 127 := u5x1 h.g35.c4473 b18 b42 b50 b58
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b298 : ¬ v 298 := u3x0 h.g48.c6739 (neg2 b127) b59
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b44 : v 44 := u7x0 (d9105 v h) (neg2 b204) b320 b348 b376 b292 (neg2 b240)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b60 : ¬ v 60 := u4x3 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d9235 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x4 h.g36.c4545 b26 b132 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b163 : v 163 := u5x2 h.g40.c5295 b21 (neg2 b136) b53 b61
  have b20 : ¬ v 20 := u4x1 h.g5.c485 (neg2 b18) (neg2 b58) (neg2 b60)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u12x12 (d9117 v h) (neg2 b204) b20 (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 b51

theorem d9236 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ ¬ v 168 ∨ v 51 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b199 : ¬ v 199 := u8x0 (d8994 v h) b376 b320 b348 (neg2 b240) b44 b43 b292
  have b235 : v 235 := u4x1 (d8011 v h) b17 b199 b41
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d9018 v h) (neg2 b163) b379 b351 b90 b381 b297 b353 b51 b295

theorem d9237 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 59 ∨ ¬ v 58 ∨ ¬ v 168 ∨ v 51 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ v 19 ∨ ¬ v 18 ∨ ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b20 : ¬ v 20 := u4x1 h.g5.c485 (neg2 b18) (neg2 b58) (neg2 b60)
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b282 : ¬ v 282 := u3x0 h.g46.c6607 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  exact u13x13 (d8990 v h) (neg2 b199) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b19 b51 b20 b281

theorem d9238 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 379 ∨ v 295 ∨ v 351 ∨ ¬ v 163 ∨ v 90 ∨ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d9018 v h) (neg2 b163) b379 b351 b90 b381 b297 b353 b51 b295

theorem d9239 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 25 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b204 : ¬ v 204 := u7x0 (d9235 v h) (neg2 b168) (neg2 b49) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b58 : v 58 := u7x0 (d9236 v h) (neg2 b168) b51 (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b41 : v 41 := u5x2 h.g34.c4304 b25 b132 b204 b57
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4798 b132 b43 b51 b59
  have b199 : ¬ v 199 := u16x0 (d9237 v h) b382 b354 b326 b93 b59 (neg2 b58) (neg2 b168) b51 b365 b337 b309 b281 b19 (neg2 b18) (neg2 b240)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b163 : v 163 := u4x1 (d7995 v h) b17 b199 b57
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b52 : v 52 := u9x7 (d8957 v h) (neg2 b240) b352 b296 b380 b379 b351 b90 b295
  have b35 : v 35 := u5x1 h.g37.c4762 b6 (neg2 b163) b51 b59
  have b44 : ¬ v 44 := u4x1 h.g8.c703 (neg2 b41) (neg2 b49) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b235 : ¬ v 235 := u7x0 (d9238 v h) b379 b295 b351 (neg2 b163) b90 b51
  have b15 : ¬ v 15 := u8x0 (d8218 v h) (neg2 b2) (neg2 b18) (neg2 b41) (neg2 b1) b235 b199 b127
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b78 : v 78 := u7x1 (d9065 v h) b80 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b95 : ¬ v 95 := u3x1 h.g26.c3547 (neg2 b166) b60
  exact u2x2 h.g31.c4004 (neg2 b238) b95

theorem d9240 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 44 ∨ ¬ v 36 ∨ ¬ v 204 ∨ ¬ v 27 ∨ v 59 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b35 : ¬ v 35 := u4x2 h.g6.c518 (neg2 b27) (neg2 b28) (neg2 b36)
  have b43 : ¬ v 43 := u4x2 h.g6.c546 (neg2 b27) (neg2 b28) (neg2 b44)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u4x4 h.g10.c1029 b69 b70 b71 b72

theorem d9241 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 199 ∨ v 382 ∨ v 354 ∨ v 326 ∨ v 93 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d9242 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  exact u5x5 (d8963 v h) (neg2 b204) (neg2 b240) b41 b44 b292

theorem d9243 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 204 ∨ ¬ v 27 ∨ ¬ v 58 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 51 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b44 : ¬ v 44 := u13x1 (d9240 v h) (neg2 b158) (neg2 b36) (neg2 b204) (neg2 b27) b59 b369 b341 b313 b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b35 : ¬ v 35 := u4x2 h.g6.c518 (neg2 b27) (neg2 b28) (neg2 b36)
  have b41 : v 41 := u4x0 (d9242 v h) b44 (neg2 b204) (neg2 b240)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b8 : v 8 := u5x0 h.g38.c4958 b122 b44 (neg2 b204) b60
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d9244 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b168 : ¬ v 168 := u7x0 (d9239 v h) b25 (neg2 b49) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b27 : v 27 := u5x0 h.g37.c4780 b132 b168 b51 b59
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b199 : ¬ v 199 := u12x0 (d9243 v h) (neg2 b204) (neg2 b27) (neg2 b58) b369 b341 b313 b51 (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u4x1 (d7995 v h) b17 b199 b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b20 : v 20 := u12x1 (d9117 v h) (neg2 b204) (neg2 b240) b310 b282 b338 b366 b365 b337 b309 b281 b51
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d9245 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u6x0 (d9244 v h) (neg2 b49) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b58 : v 58 := u7x0 (d9236 v h) (neg2 b168) b51 (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b199 : v 199 := u4x2 (d7995 v h) b17 b163 b57
  exact u16x16 (d9237 v h) (neg2 b199) b382 b354 b326 b93 b59 (neg2 b58) (neg2 b168) b51 b365 b337 b309 b281 b19 (neg2 b18) (neg2 b240)

theorem d9246 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b25 : v 25 := u6x0 (d9244 v h) (neg2 b49) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b168 : ¬ v 168 := u6x0 (d9245 v h) (neg2 b49) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b59 : v 59 := u5x4 h.g37.c4780 b27 b132 b168 b51
  exact u4x4 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58) (neg2 b59)

theorem d9247 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 342 ∨ v 314 ∨ v 286 ∨ v 370 ∨ v 316 ∨ v 288 ∨ v 372 ∨ v 344 ∨ ¬ v 122 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b315 : ¬ v 315 := u3x0 h.g49.c6878 (neg2 b194) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7110 (neg2 b194) b26
  exact u14x14 (d9091 v h) (neg2 b122) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26

theorem d9248 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u5x0 (d9246 v h) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b51 : v 51 := u7x2 (d9236 v h) b58 (neg2 b168) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b235 : v 235 := u4x1 (d8017 v h) b17 b41 b49
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b27 : v 27 := u5x0 h.g37.c4782 b132 (neg2 b163) b204 (neg2 b235)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b35 : v 35 := u5x1 h.g37.c4747 b6 b158 b194 b59
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9249 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b49 : ¬ v 49 := u5x0 (d9246 v h) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u6x0 (d9248 v h) (neg2 b168) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b58 : v 58 := u5x4 h.g36.c4554 b26 b132 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b127 : ¬ v 127 := u4x1 (d8967 v h) (neg2 b261) (neg2 b5) (neg2 b1)
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4792 b132 b43 b204 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b153 : ¬ v 153 := u4x1 (d8010 v h) b57 b49 b17
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b164 : ¬ v 164 := u2x0 (d7948 v h) b7
  have b235 : ¬ v 235 := u7x3 (d9030 v h) b51 b49 b50 b295 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b35 : v 35 := u5x1 h.g37.c4762 b6 (neg2 b163) b51 b59
  have b15 : ¬ v 15 := u8x0 (d8218 v h) (neg2 b2) (neg2 b18) (neg2 b41) (neg2 b1) b235 b199 b127
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b371 : ¬ v 371 := u2x0 h.g54.c7340 b220
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b384 : ¬ v 384 := u2x0 h.g56.c7448 b220
  have b24 : ¬ v 24 := u4x1 h.g5.c414 (neg2 b20) (neg2 b36) (neg2 b40)
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b44 : ¬ v 44 := u4x2 h.g7.c638 (neg2 b36) (neg2 b40) (neg2 b48)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b78 : v 78 := u7x1 (d9065 v h) b80 b44 b77 (neg2 b41) b7 (neg2 b1)
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b165 : ¬ v 165 := u3x0 h.g26.c3536 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b167 : ¬ v 167 := u2x0 h.g26.c3548 b88
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b166 : v 166 := u5x3 h.g26.c3556 (neg2 b168) b164 b165 b167
  have b87 : ¬ v 87 := u3x1 h.g32.c4010 (neg2 b238) b44
  exact u2x2 h.g26.c3540 (neg2 b166) b87

theorem d9250 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u5x0 (d9246 v h) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b57 : ¬ v 57 := u6x0 (d9248 v h) (neg2 b168) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b41 : v 41 := u4x0 (d8019 v h) b57 b49 b17
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b58 : v 58 := u5x4 h.g36.c4554 b26 b132 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b199 : ¬ v 199 := u7x1 (d9241 v h) (neg2 b163) b382 b354 b326 b93 b59
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b27 : v 27 := u5x0 h.g37.c4792 b132 b43 b204 b59
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b158 : ¬ v 158 := u3x1 h.g45.c6506 (neg2 b270) b26
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b51 : v 51 := u6x0 (d9249 v h) (neg2 b168) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b35 : ¬ v 35 := u4x0 h.g7.c658 (neg2 b36) (neg2 b51) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b194 : v 194 := u5x3 h.g37.c4747 b6 b35 b158 b59
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  exact u11x11 (d9247 v h) (neg2 b194) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26

theorem d9251 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b49 : ¬ v 49 := u5x0 (d9246 v h) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x0 (d9250 v h) (neg2 b18) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b163 : v 163 := u4x2 (d8001 v h) b49 b57 b17
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b204 : v 204 := u5x3 h.g37.c4783 b27 b132 (neg2 b163) b59
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b20 : ¬ v 20 := u4x1 h.g5.c485 (neg2 b18) (neg2 b58) (neg2 b60)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g21.c2899 b59 b73 b74 b75 b76

theorem d9252 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b163 : v 163 := u5x2 h.g35.c4482 b18 (neg2 b122) b50 b58
  have b298 : ¬ v 298 := u3x0 h.g48.c6738 (neg2 b122) b58
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b235 : ¬ v 235 := u7x0 (d9238 v h) b379 b295 b351 (neg2 b163) b90 b51
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b35 : v 35 := u5x1 h.g37.c4762 b6 (neg2 b163) b51 b59
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b17 : ¬ v 17 := u4x0 h.g5.c451 (neg2 b20) (neg2 b49) (neg2 b52)
  have b199 : v 199 := u5x3 h.g34.c4275 b17 b33 b41 b235
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : v 93 := u7x5 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b59
  exact u4x4 h.g48.c6760 (neg2 b93) b298 b299 b300

theorem d9253 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 57 ∨ v 51 ∨ v 274 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b27 : v 27 := u5x0 h.g37.c4798 b132 b43 b51 b59
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b204 : v 204 := u5x3 h.g34.c4304 b25 b132 b41 b57
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d9254 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 43 ∨ ¬ v 58 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b29 : v 29 := u5x0 h.g41.c5394 (neg2 b136) b45 b53 b61
  have b10 : v 10 := u5x0 h.g40.c5232 (neg2 b136) b45 b53 b61
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  exact u6x6 (d9202 v h) b28 (neg2 b204) (neg2 b168) b25 (neg2 b240) b7

theorem d9255 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 271 ∨ v 42 ∨ v 41 ∨ v 27 ∨ v 57 ∨ ¬ v 49 ∨ ¬ v 168 ∨ v 18 ∨ v 26 ∨ ¬ v 240 ∨ v 50 ∨ v 269 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b3 : v 3 := u4x0 (d7986 v h) b41 b57 b194
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b52 : v 52 := u9x4 (d8987 v h) (neg2 b127) (neg2 b240) b90 b51 b50 b295 (neg2 b5) (neg2 b1)
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d9256 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u8x0 (d9253 v h) b59 b57 b51 b274 (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b43 : v 43 := u5x2 h.g37.c4798 b27 b132 b51 b59
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b204 : ¬ v 204 := u8x0 (d9254 v h) (neg2 b43) (neg2 b58) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b262 : ¬ v 262 := u15x0 (d9255 v h) b271 b42 b41 b27 b57 (neg2 b49) (neg2 b168) b18 b26 (neg2 b240) b50 b269 (neg2 b5) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u3x3 h.g45.c6465 (neg2 b265) (neg2 b122) b18

theorem d9257 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u7x0 (d9256 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u8x0 (d9253 v h) b59 b57 b51 b274 (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b43 : ¬ v 43 := u8x1 (d9254 v h) (neg2 b204) (neg2 b58) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b28 : v 28 := u6x0 (d9202 v h) (neg2 b204) (neg2 b168) b25 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b35 : ¬ v 35 := u4x2 h.g6.c518 (neg2 b27) (neg2 b28) (neg2 b36)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  exact u3x3 h.g45.c6441 (neg2 b262) (neg2 b168) b8

theorem d9258 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 345 ∨ v 317 ∨ v 373 ∨ ¬ v 235 ∨ ¬ v 199 ∨ ¬ v 158 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d9259 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 262 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b204 : ¬ v 204 := u7x0 (d9257 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b27 : v 27 := u7x0 (d9256 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u5x2 h.g34.c4304 b25 b132 b204 b57
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b58 : v 58 := u8x0 (d9253 v h) b59 b57 b51 b274 (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b189 : ¬ v 189 := u4x0 (d7998 v h) b17 b57 b163
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b235 : v 235 := u5x4 h.g35.c4525 b18 b34 b42 b50
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b35 : v 35 := u9x0 (d9258 v h) b345 b317 b373 (neg2 b235) (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b122 : v 122 := u5x1 h.g37.c4717 b6 b43 b51 b59
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  exact u8x8 (d9040 v h) (neg2 b122) b17 b381 b297 b353 b51 b50 b295

theorem d9260 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 294 ∨ v 378 ∨ v 322 ∨ v 350 ∨ ¬ v 199 ∨ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b294 : ¬ v 294 := fun z => rejected (Or.inr (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b85 : v 85 := u9x8 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320
  exact u4x4 h.g47.c6710 (neg2 b85) b292 b293 b294

theorem d9261 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 6 ∨ ¬ v 235 ∨ ¬ v 60 ∨ ¬ v 199 ∨ ¬ v 8 ∨ ¬ v 158 ∨ ¬ v 58 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u4x0 h.g8.c681 (neg2 b36) (neg2 b58) (neg2 b60)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  exact u9x9 (d9258 v h) b35 b345 b317 b373 (neg2 b235) (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)

theorem d9262 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 59 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u7x0 (d9256 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u7x0 (d9257 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x2 h.g34.c4304 b25 b132 b204 b57
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b230 : ¬ v 230 := u5x4 h.g36.c4553 b26 b132 b42 b50
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b58 : v 58 := u8x0 (d9253 v h) b59 b57 b51 b274 (neg2 b5) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b225 : ¬ v 225 := u3x1 h.g46.c6521 (neg2 b272) b25
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b17 : v 17 := u8x0 (d9259 v h) (neg2 b262) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b127 : ¬ v 127 := u12x10 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) b51
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b6 : v 6 := u5x0 h.g36.c4709 b122 b43 b194 b230
  have b36 : ¬ v 36 := u10x0 (d9261 v h) (neg2 b6) (neg2 b235) (neg2 b60) (neg2 b199) (neg2 b8) (neg2 b158) (neg2 b58) (neg2 b2) (neg2 b1)
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b28 : v 28 := u10x0 (d9089 v h) (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7
  exact u4x4 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27) (neg2 b28)

theorem d9263 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u7x0 (d9256 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b204 : ¬ v 204 := u7x0 (d9257 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x2 h.g34.c4304 b25 b132 b204 b57
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b262 : ¬ v 262 := u7x0 (d9262 v h) b59 (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b235 : v 235 := u5x4 h.g35.c4498 b18 (neg2 b122) b42 b50
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b163 : ¬ v 163 := u7x4 (d9238 v h) (neg2 b235) b379 b295 b351 b90 b51
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d9264 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b57 : ¬ v 57 := u6x0 (d9252 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u6x0 (d9263 v h) (neg2 b49) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b163 : v 163 := u5x2 h.g35.c4482 b18 (neg2 b122) b50 b58
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b235 : ¬ v 235 := u7x0 (d9238 v h) b379 b295 b351 (neg2 b163) b90 b51
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b52 : v 52 := u10x8 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b295
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b25 : v 25 := u5x0 h.g34.c4304 b132 b41 b204 b57
  have b28 : ¬ v 28 := u4x1 h.g6.c563 (neg2 b25) (neg2 b49) (neg2 b52)
  have b17 : ¬ v 17 := u4x0 h.g5.c451 (neg2 b20) (neg2 b49) (neg2 b52)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b199 : ¬ v 199 := u9x0 (d9210 v h) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d9265 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 51 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u7x3 (d9030 v h) b51 b49 b50 b295 (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b57 : v 57 := u8x2 (d9253 v h) b58 b59 b51 b274 (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b27 : v 27 := u5x0 h.g37.c4798 b132 b43 b51 b59
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b326 : ¬ v 326 := u3x0 h.g50.c6970 (neg2 b122) b58
  have b163 : v 163 := u5x2 h.g35.c4482 b18 (neg2 b122) b50 b58
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b35 : v 35 := u5x1 h.g37.c4762 b6 (neg2 b163) b51 b59
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b11 : ¬ v 11 := u9x0 (d9073 v h) (neg2 b35) (neg2 b57) (neg2 b27) b204 (neg2 b42) (neg2 b5) (neg2 b2) (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b93 : ¬ v 93 := u3x1 h.g22.c3101 (neg2 b101) b58
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b36 : v 36 := u5x1 h.g38.c4990 b8 b158 b194 (neg2 b240)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : v 79 := u7x0 (d9184 v h) b60 b78 (neg2 b57) b77 b7 (neg2 b1)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b95 : ¬ v 95 := u3x1 h.g22.c3183 (neg2 b111) b60
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  exact u3x3 h.g23.c3257 (neg2 b121) (neg2 b96) b58

theorem d9266 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 51 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u7x0 (d9265 v h) b51 b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u7x3 (d9030 v h) b51 b49 b50 b295 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b43 : v 43 := u5x2 h.g37.c4798 b27 b132 b51 b59
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b34 : v 34 := u5x1 h.g35.c4507 b18 b163 b50 b235
  have b127 : v 127 := u5x1 h.g35.c4453 b18 b163 b50 b235
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b25 : v 25 := u5x0 h.g34.c4310 b132 b41 b49 b57
  have b230 : ¬ v 230 := u5x4 h.g36.c4553 b26 b132 b42 b50
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b261 : ¬ v 261 := u4x0 (d8967 v h) (neg2 b127) (neg2 b5) (neg2 b1)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b158 : v 158 := u5x2 h.g37.c4751 b6 b35 b51 b230
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b199 : ¬ v 199 := u9x0 (d9210 v h) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7
  have b204 : ¬ v 204 := u10x1 (d9095 v h) b28 b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9267 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b235 : ¬ v 235 := u7x3 (d9030 v h) b51 b49 b50 b295 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u7x0 (d9265 v h) b51 b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b27 : v 27 := u7x0 (d9266 v h) b51 b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x2 (d8046 v h) b25 b57 b49
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b230 : ¬ v 230 := u5x4 h.g36.c4553 b26 b132 b42 b50
  have b122 : ¬ v 122 := u5x1 h.g35.c4498 b18 b42 b50 b235
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b204 : ¬ v 204 := u6x1 (d9202 v h) b28 (neg2 b168) b25 (neg2 b240) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  exact u12x12 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) (neg2 b127) b51

theorem d9268 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b51 : v 51 := u6x0 (d9267 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b27 : v 27 := u5x0 h.g37.c4792 b132 b43 b204 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b225 : ¬ v 225 := u5x4 h.g34.c4309 b25 b132 b41 b49
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b35 : v 35 := u5x1 h.g37.c4747 b6 b158 b194 b59
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9269 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 20 ∨ v 41 ∨ v 163 ∨ v 6 ∨ v 230 ∨ ¬ v 158 ∨ v 57 ∨ ¬ v 58 ∨ ¬ v 51 ∨ ¬ v 52 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ ¬ v 168 ∨ v 18 ∨ ¬ v 240 ∨ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b127 : v 127 := u5x1 h.g39.c5020 b20 b163 (neg2 b204) (neg2 b240)
  have b42 : ¬ v 42 := u4x0 h.g8.c737 (neg2 b44) (neg2 b58) (neg2 b60)
  have b43 : ¬ v 43 := u4x0 h.g8.c714 (neg2 b44) (neg2 b51) (neg2 b52)
  exact u17x17 (d9147 v h) b6 b57 b230 (neg2 b127) b18 (neg2 b36) (neg2 b204) (neg2 b51) b43 b42 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50

theorem d9270 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 163 ∨ v 270 ∨ v 230 ∨ ¬ v 8 ∨ ¬ v 158 ∨ v 27 ∨ v 57 ∨ ¬ v 58 ∨ ¬ v 51 ∨ v 59 ∨ v 49 ∨ ¬ v 168 ∨ v 18 ∨ ¬ v 240 ∨ v 50 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b6 : ¬ v 6 := u4x0 h.g3.c322 (neg2 b8) (neg2 b51) (neg2 b52)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b3 : v 3 := u4x0 (d7992 v h) b57 b41 b49
  have b25 : v 25 := u5x0 h.g34.c4310 b132 b41 b49 b57
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b204 : ¬ v 204 := u20x0 (d9269 v h) b20 b41 b163 b6 b230 (neg2 b158) b57 (neg2 b58) (neg2 b51) (neg2 b52) b379 b351 b323 b89 (neg2 b168) b18 (neg2 b240) b50 b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b43 : v 43 := u5x2 h.g37.c4792 b27 b132 b204 b59
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  exact u9x9 (d9210 v h) (neg2 b199) b28 (neg2 b168) b369 b341 b313 b27 (neg2 b240) b7

theorem d9271 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 27 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b58 : v 58 := u6x0 (d9268 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b51 : v 51 := u6x0 (d9267 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b230 : ¬ v 230 := u5x4 h.g36.c4544 b26 b132 (neg2 b158) b50
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b6 : ¬ v 6 := u4x0 h.g3.c322 (neg2 b8) (neg2 b51) (neg2 b52)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b41 : v 41 := u19x0 (d9270 v h) b163 b270 b230 (neg2 b8) (neg2 b158) b27 b57 (neg2 b58) (neg2 b51) b59 b49 (neg2 b168) b18 (neg2 b240) b50 b7 (neg2 b5) (neg2 b2)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b204 : v 204 := u5x3 h.g37.c4792 b27 b132 b43 b59
  have b199 : ¬ v 199 := u5x3 h.g37.c4795 b27 b132 b43 b59
  have b36 : v 36 := u5x1 h.g38.c4921 b7 (neg2 b168) (neg2 b204) (neg2 b240)
  have b127 : ¬ v 127 := u17x3 (d9147 v h) b6 b57 b230 b18 (neg2 b36) (neg2 b204) (neg2 b51) b43 b42 (neg2 b168) b379 b351 b323 b89 (neg2 b158) b50
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d9272 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b262 : ¬ v 262 := u7x0 (d9271 v h) b27 b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u5x5 h.g37.c4783 b27 b132 (neg2 b163) b204 b59

theorem d9273 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u6x0 (d9272 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b51 : v 51 := u6x0 (d9267 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b204 : ¬ v 204 := u6x1 (d9202 v h) b28 (neg2 b168) b25 (neg2 b240) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b58 : v 58 := u6x0 (d9268 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b41 : v 41 := u4x2 (d8046 v h) b25 b57 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b6 : ¬ v 6 := u4x0 h.g3.c322 (neg2 b8) (neg2 b51) (neg2 b52)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g37.c4768 b6 b43 (neg2 b199) b59
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9274 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b51 : v 51 := u6x0 (d9267 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u6x0 (d9268 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b27 : v 27 := u6x0 (d9272 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x1 h.g6.c574 (neg2 b27) (neg2 b51) (neg2 b52)
  have b41 : v 41 := u4x2 (d8046 v h) b25 b57 b49
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b262 : ¬ v 262 := u6x0 (d9273 v h) b59 (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b194 : ¬ v 194 := u11x0 (d9247 v h) b342 b314 b286 b370 b316 b288 b372 b344 (neg2 b122) b26
  have b235 : v 235 := u5x4 h.g35.c4498 b18 (neg2 b122) b42 b50
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b35 : v 35 := u5x1 h.g37.c4764 b6 b43 b194 (neg2 b235)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9275 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b49 : ¬ v 49 := u5x0 (d9264 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u5x0 (d9274 v h) (neg2 b168) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b42 : v 42 := u5x2 h.g36.c4554 b26 b132 b50 b58
  have b158 : ¬ v 158 := u5x2 h.g36.c4545 b26 b132 b50 b58
  have b41 : ¬ v 41 := u4x2 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b25 : v 25 := u5x0 h.g34.c4310 b132 b41 b49 b57
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b163 : v 163 := u5x2 h.g35.c4482 b18 (neg2 b122) b50 b58
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d9276 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 262 ∨ v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9275 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b27 : v 27 := u5x0 h.g37.c4780 b132 b168 b51 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b36 : ¬ v 36 := u13x2 (d9240 v h) (neg2 b158) (neg2 b44) (neg2 b204) (neg2 b27) b59 b369 b341 b313 b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x2 h.g6.c546 (neg2 b27) (neg2 b28) (neg2 b44)
  have b153 : v 153 := u5x2 h.g38.c4912 b7 b36 (neg2 b204) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b291 : ¬ v 291 := u3x0 h.g47.c6681 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b373 : ¬ v 373 := u5x0 (d8608 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b345 : ¬ v 345 := u5x0 (d8610 v h) (neg2 b2) (neg2 b1) (neg2 b153) (neg2 b158)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u6x0 (d8604 v h) (neg2 b1) b291 (neg2 b2) (neg2 b158) b290
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b82 : v 82 := u4x1 h.g15.c1761 b81 b83 b84
  have b35 : v 35 := u5x1 h.g37.c4771 b6 b43 b51 b59
  have b317 : v 317 := u4x1 h.g50.c6917 (neg2 b82) b318 b319
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  exact u3x3 h.g49.c6894 (neg2 b317) (neg2 b153) b33

theorem d9277 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9275 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b27 : v 27 := u5x0 h.g37.c4780 b132 b168 b51 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b230 : ¬ v 230 := u5x4 h.g35.c4535 b26 b132 b168 b50
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b44 : ¬ v 44 := u6x0 (d9276 v h) (neg2 b262) b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b36 : v 36 := u5x1 h.g38.c4930 b7 b44 (neg2 b204) (neg2 b240)
  have b41 : v 41 := u4x0 (d9242 v h) b44 (neg2 b204) (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g6.c518 (neg2 b27) (neg2 b28) (neg2 b36)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : v 6 := u5x0 h.g37.c4771 b35 b43 b51 b59
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b27) (neg2 b28)
  exact u5x5 h.g38.c4956 b8 b122 b44 (neg2 b204) b230

theorem d9278 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9275 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b90 : ¬ v 90 := u4x0 (d9022 v h) b18 b51 b50
  have b27 : v 27 := u5x0 h.g37.c4780 b132 b168 b51 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b262 : ¬ v 262 := u5x0 (d9277 v h) b51 (neg2 b5) (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b235 : ¬ v 235 := u7x0 (d9238 v h) b379 b295 b351 (neg2 b163) b90 b51
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b42 : v 42 := u5x2 h.g35.c4498 b18 (neg2 b122) b50 b235
  have b41 : ¬ v 41 := u10x2 (d9063 v h) (neg2 b261) b26 b18 (neg2 b163) b235 (neg2 b240) (neg2 b5) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x1 h.g8.c737 (neg2 b42) (neg2 b58) (neg2 b60)
  exact u4x4 (d9242 v h) b41 b44 (neg2 b204) (neg2 b240)

theorem d9279 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 267 ∨ ¬ v 204 ∨ ¬ v 25 ∨ v 18 ∨ v 26 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b20 : ¬ v 20 := u4x1 h.g4.c367 (neg2 b17) (neg2 b25) (neg2 b28)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u5x5 h.g14.c1680 b27 b73 b74 b75 b76

theorem d9280 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u4x0 (d9051 v h) (neg2 b5) (neg2 b1) (neg2 b2)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b50 : ¬ v 50 := u4x0 (d9131 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u4x0 (d9199 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x0 (d9234 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x0 (d9251 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9275 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b58 : v 58 := u5x4 h.g35.c4536 b26 b132 b168 b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4535 b26 b132 b168 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b51 : v 51 := u4x0 (d9278 v h) (neg2 b5) (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b204 : v 204 := u5x3 h.g37.c4774 b27 b132 b168 b59
  have b199 : ¬ v 199 := u5x3 h.g37.c4777 b27 b132 b168 b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b158 : ¬ v 158 := u10x0 (d9279 v h) b267 (neg2 b204) (neg2 b25) b18 b26 (neg2 b240) b7 (neg2 b5) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b122 : v 122 := u4x0 h.g34.c4365 b158 b194 b230
  have b266 : v 266 := u3x2 (d7543 v h) (neg2 b271) b262
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b313 : ¬ v 313 := u3x0 h.g49.c6862 (neg2 b122) b26
  have b369 : ¬ v 369 := u3x0 h.g54.c7326 (neg2 b122) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b28 : v 28 := u10x0 (d9095 v h) (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7
  have b8 : ¬ v 8 := u4x1 h.g2.c227 (neg2 b3) (neg2 b25) (neg2 b28)
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g12.c1355 b18 b69 b70 b71 b72

theorem d9281 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 28 ∨ ¬ v 204 ∨ v 153 ∨ v 371 ∨ v 343 ∨ v 315 ∨ v 25 ∨ v 7 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9282 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 44 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 371 ∨ v 343 ∨ v 315 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 77 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g18.c2330 b44 b77 b78 b79 b80

theorem d9285 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 11 ∨ v 6 ∨ ¬ v 199 ∨ v 7 ∨ v 27 ∨ v 51 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b80 : ¬ v 80 := u3x1 h.g29.c3751 (neg2 b198) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b79 : v 79 := u4x2 (d7916 v h) b80 b7 b11
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d9286 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 18 ∨ ¬ v 35 ∨ v 153 ∨ v 163 ∨ ¬ v 43 ∨ ¬ v 26 ∨ v 7 ∨ v 27 ∨ v 51 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b36 : v 36 := u10x0 (d9281 v h) b28 (neg2 b204) b153 b371 b343 b315 b25 b7 (neg2 b168)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x3 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43)
  have b19 : ¬ v 19 := u4x0 h.g4.c406 (neg2 b20) (neg2 b35) (neg2 b36)
  have b235 : ¬ v 235 := u13x0 (d9282 v h) b44 b342 b314 b370 b371 b343 b315 b369 b341 b313 b77 b27
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b70 : ¬ v 70 := u8x0 (d9285 v h) b11 b6 (neg2 b199) b7 b27 b51 b5
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b113 : ¬ v 113 := u2x1 (d8145 v h) (neg2 b101)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b52 : v 52 := u13x2 (d9166 v h) b89 b113 b90 (neg2 b199) b19 b17 b51 (neg2 b49) b25 b27 b7 (neg2 b1)
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d9287 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 41 ∨ v 189 ∨ v 17 ∨ ¬ v 35 ∨ ¬ v 270 ∨ v 371 ∨ v 343 ∨ v 315 ∨ v 25 ∨ ¬ v 43 ∨ v 7 ∨ v 27 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b78 : v 78 := u9x0 (d9195 v h) b113 b44 b17 (neg2 b41) b25 b27 b7 (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  have b28 : v 28 := u10x0 (d9178 v h) b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b30 : v 30 := u3x2 h.g45.c6509 (neg2 b270) (neg2 b176)
  exact u4x4 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b28) (neg2 b30)

theorem d9288 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 6 ∨ v 113 ∨ ¬ v 41 ∨ ¬ v 18 ∨ v 25 ∨ v 163 ∨ v 7 ∨ v 27 ∨ v 51 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b78 : v 78 := u9x0 (d9195 v h) b113 b44 b17 (neg2 b41) b25 b27 b7 (neg2 b1)
  have b235 : ¬ v 235 := u13x0 (d9282 v h) b44 b342 b314 b370 b371 b343 b315 b369 b341 b313 b77 b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b70 : ¬ v 70 := u8x0 (d9285 v h) b11 b6 (neg2 b199) b7 b27 b51 b5
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d9289 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 6 ∨ ¬ v 41 ∨ ¬ v 18 ∨ ¬ v 35 ∨ v 25 ∨ v 163 ∨ ¬ v 43 ∨ v 7 ∨ v 27 ∨ v 51 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b44 : v 44 := u16x0 (d9288 v h) b342 b314 b370 b6 b113 (neg2 b41) (neg2 b18) b25 b163 b7 b27 b51 (neg2 b49) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b225 : v 225 := u5x4 h.g38.c4923 b7 b36 (neg2 b168) b52
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9290 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 20 ∨ v 6 ∨ v 113 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 199 ∨ v 25 ∨ v 7 ∨ v 27 ∨ v 51 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b11 : v 11 := u8x1 (d9285 v h) (neg2 b70) b6 (neg2 b199) b7 b27 b51 b5
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  exact u5x5 h.g13.c1457 b20 b77 b22 (neg2 b75) b80

theorem d9291 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 7 ∨ v 27 ∨ v 240 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b35 : v 35 := u5x1 h.g36.c4672 b5 b153 b51 b59
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b204 : ¬ v 204 := u15x0 (d9286 v h) (neg2 b18) (neg2 b35) b153 b163 (neg2 b43) (neg2 b26) b7 b27 b51 (neg2 b8) (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : ¬ v 6 := u16x0 (d9287 v h) (neg2 b41) b189 b17 (neg2 b35) (neg2 b270) b371 b343 b315 b25 (neg2 b43) b7 b27 (neg2 b262) (neg2 b168) (neg2 b1)
  have b28 : v 28 := u15x0 (d9289 v h) b6 (neg2 b41) (neg2 b18) (neg2 b35) b25 b163 (neg2 b43) b7 b27 b51 (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  have b78 : ¬ v 78 := u13x0 (d9290 v h) b20 b6 b113 b17 (neg2 b18) (neg2 b199) b25 b7 b27 b51 b5 (neg2 b2)
  have b44 : v 44 := u9x2 (d9195 v h) b78 b113 b17 (neg2 b41) b25 b27 b7 (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b60 : v 60 := u5x4 h.g38.c4916 b7 b36 b153 b52
  have b57 : ¬ v 57 := u4x2 h.g8.c731 (neg2 b41) (neg2 b44) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g7.c597 (neg2 b26) (neg2 b28) (neg2 b60)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9292 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 27 ∨ v 240 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b35 : v 35 := u5x1 h.g36.c4672 b5 b153 b51 b59
  have b18 : ¬ v 18 := u11x0 (d9291 v h) b7 b27 b240 b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b28 : ¬ v 28 := u4x1 h.g7.c597 (neg2 b26) (neg2 b58) (neg2 b60)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b36 : v 36 := u10x7 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 (neg2 b168) b25
  have b44 : v 44 := u13x1 (d9282 v h) (neg2 b235) b342 b314 b370 b371 b343 b315 b369 b341 b313 b77 b27
  exact u4x4 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d9293 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 52 ∨ ¬ v 7 ∨ ¬ v 158 ∨ ¬ v 168 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b60 : v 60 := u5x4 h.g39.c5033 b20 b127 (neg2 b168) b52
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9294 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 158 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b20 : v 20 := u8x0 (d9293 v h) b52 (neg2 b7) (neg2 b158) (neg2 b168) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9295 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 9 ∨ ¬ v 199 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9296 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b240 : v 240 := u10x2 (d9292 v h) b7 b27 b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u5x2 h.g37.c4789 b27 b132 b51 b59
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b18 : ¬ v 18 := u4x2 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b21)
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d9297 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ v 163 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : v 153 := u5x2 h.g36.c4672 b5 b35 b51 b59
  have b235 : ¬ v 235 := u9x4 (d9258 v h) b35 b345 b317 b373 (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)
  have b13 : v 13 := u9x1 (d8704 v h) (neg2 b2) (neg2 b1) (neg2 b49) b73 (neg2 b153) b163 b35 b5
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d9298 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 163 ∨ ¬ v 199 ∨ ¬ v 18 ∨ ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  exact u5x5 h.g40.c5295 b21 (neg2 b136) b163 b53 b61

theorem d9299 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ v 312 ∨ v 308 ∨ v 235 ∨ v 163 ∨ v 19 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b35 : v 35 := u11x0 (d9297 v h) b34 b163 (neg2 b199) (neg2 b18) b51 (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b310 : v 310 := u10x1 (d9141 v h) (neg2 b199) b19 b105 b309 b312 b308 b306 b305 b6
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

theorem d9300 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 163 ∨ ¬ v 26 ∨ ¬ v 267 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b136 : ¬ v 136 := u9x0 (d9298 v h) b163 (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : v 27 := u8x0 (d9296 v h) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b36 : ¬ v 36 := u16x0 (d9299 v h) (neg2 b20) b312 b308 b235 b163 b19 (neg2 b199) (neg2 b18) b51 (neg2 b8) (neg2 b262) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4920 b7 b36 (neg2 b168) (neg2 b204)
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9301 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 204 ∨ ¬ v 26 ∨ v 240 ∨ v 132 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b30 : v 30 := u5x0 h.g42.c5675 b132 (neg2 b176) b204 b240
  exact u4x4 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26) (neg2 b30)

theorem d9302 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 306 ∨ ¬ v 35 ∨ v 163 ∨ v 19 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b136 : ¬ v 136 := u9x0 (d9298 v h) b163 (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b20 : ¬ v 20 := u16x1 (d9299 v h) (neg2 b36) b312 b308 b235 b163 b19 (neg2 b199) (neg2 b18) b51 (neg2 b8) (neg2 b262) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  exact u10x10 (d9141 v h) (neg2 b199) b310 b19 b105 b309 b312 b308 b306 b305 b6

theorem d9303 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 342 ∨ v 370 ∨ v 344 ∨ v 372 ∨ ¬ v 60 ∨ v 306 ∨ ¬ v 41 ∨ v 204 ∨ v 308 ∨ v 305 ∨ v 369 ∨ v 341 ∨ v 77 ∨ ¬ v 26 ∨ v 240 ∨ ¬ v 267 ∨ ¬ v 18 ∨ v 132 ∨ ¬ v 8 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b3 : ¬ v 3 := u4x0 h.g4.c339 (neg2 b8) (neg2 b57) (neg2 b60)
  have b52 : ¬ v 52 := u4x1 h.g9.c759 (neg2 b49) (neg2 b57) (neg2 b60)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b30 : ¬ v 30 := u4x3 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b26)
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b371 : ¬ v 371 := u3x0 h.g54.c7346 (neg2 b212) b30
  have b54 : ¬ v 54 := u4x3 h.g8.c705 (neg2 b41) (neg2 b46) (neg2 b49)
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d9304 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 368 ∨ v 340 ∨ v 11 ∨ v 367 ∨ v 339 ∨ v 17 ∨ ¬ v 168 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  exact u4x4 (d7889 v h) b75 b76 b11 b5

theorem d9305 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 240 ∨ ¬ v 267 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : v 27 := u8x0 (d9296 v h) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b136 : ¬ v 136 := u9x0 (d9298 v h) b163 (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b204 : ¬ v 204 := u12x0 (d9300 v h) b163 (neg2 b26) (neg2 b267) (neg2 b18) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b153 : ¬ v 153 := u5x2 h.g34.c4293 b25 b132 b204 b240
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b35 : v 35 := u5x1 h.g36.c4672 b5 b153 b51 b59
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b36 : ¬ v 36 := u14x0 (d9302 v h) b306 (neg2 b35) b163 b19 (neg2 b199) (neg2 b18) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b20 : v 20 := u9x0 (d9304 v h) b368 b340 b11 b367 b339 b17 (neg2 b168) b5
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  exact u21x21 (d9303 v h) (neg2 b57) b342 b370 b344 b372 (neg2 b60) b306 (neg2 b41) b204 b308 b305 b369 b341 b77 (neg2 b26) b240 (neg2 b267) (neg2 b18) b132 (neg2 b8) (neg2 b49)

theorem d9306 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 267 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b27 : v 27 := u8x0 (d9296 v h) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b163 : v 163 := u11x0 (d9305 v h) b240 (neg2 b267) (neg2 b18) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9307 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b240 : v 240 := u10x0 (d9306 v h) (neg2 b267) (neg2 b18) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b163 : v 163 := u9x1 (d9298 v h) (neg2 b136) (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9308 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 25 ∨ v 36 ∨ v 28 ∨ v 153 ∨ v 7 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u10x10 (d9281 v h) b36 b28 (neg2 b204) b153 b371 b343 b315 b25 b7 (neg2 b168)

theorem d9309 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 199 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 19 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9310 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 311 ∨ v 367 ∨ v 339 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 17 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6852 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9311 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 240 ∨ v 132 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u5x5 h.g42.c5690 b30 b132 b46 b54 b240

theorem d9312 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 248 ∨ v 275 ∨ v 36 ∨ v 28 ∨ v 153 ∨ v 7 ∨ ¬ v 158 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b204 : ¬ v 204 := u7x0 (d9308 v h) b25 b36 b28 b153 b7 (neg2 b168)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5392 b29 (neg2 b136) b45 b53 b240

theorem d9313 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 306 ∨ v 19 ∨ v 36 ∨ v 28 ∨ v 383 ∨ v 327 ∨ v 355 ∨ v 153 ∨ v 17 ∨ v 7 ∨ ¬ v 8 ∨ ¬ v 158 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b189 : v 189 := u5x3 h.g38.c4917 b7 b36 (neg2 b168) b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b57 : v 57 := u5x0 (d7784 v h) b383 b355 (neg2 b189) b327
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b240 : v 240 := u12x0 (d9312 v h) (neg2 b248) b275 b36 b28 b153 b7 (neg2 b158) (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4545 b132 (neg2 b158) b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9314 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 240 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5392 b29 (neg2 b136) b45 b53 b240

theorem d9315 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 295 ∨ v 273 ∨ v 11 ∨ v 310 ∨ v 19 ∨ v 327 ∨ v 309 ∨ v 90 ∨ v 51 ∨ v 274 ∨ v 296 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inl z))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b296 : ¬ v 296 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b89 : ¬ v 89 := u4x0 h.g48.c6735 b295 b296 b297
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  exact u3x3 h.g31.c3986 (neg2 b234) (neg2 b92) b51

theorem d9316 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 199 ∨ v 310 ∨ v 19 ∨ v 36 ∨ v 28 ∨ v 327 ∨ v 153 ∨ ¬ v 18 ∨ v 51 ∨ v 7 ∨ ¬ v 158 ∨ ¬ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b204 : ¬ v 204 := u7x0 (d9308 v h) b25 b36 b28 b153 b7 (neg2 b168)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u7x0 (d9314 v h) (neg2 b41) (neg2 b26) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b235 : ¬ v 235 := u13x0 (d9315 v h) b295 b273 b11 b310 b19 b327 b309 b90 b51 b274 b296 b5
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9317 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b27 : v 27 := u8x0 (d9296 v h) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b267 : ¬ v 267 := u9x0 (d9307 v h) (neg2 b18) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b35 : v 35 := u5x1 h.g36.c4681 b5 (neg2 b163) b51 b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b199 : ¬ v 199 := u20x0 (d9313 v h) b310 b366 b338 b306 b19 b36 b28 b383 b327 b355 b153 b17 b7 (neg2 b8) (neg2 b158) (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)
  have b240 : v 240 := u16x0 (d9316 v h) b199 b310 b19 b36 b28 b327 b153 (neg2 b18) b51 b7 (neg2 b158) (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b25 : ¬ v 25 := u4x0 h.g6.c506 (neg2 b27) (neg2 b33) (neg2 b35)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9318 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b18 : ¬ v 18 := u8x0 (d9317 v h) b51 (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u2x0 h.g29.c3747 b92
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d9319 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 199 ∨ ¬ v 51 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 49 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b153 : v 153 := u5x2 h.g36.c4669 b5 b35 (neg2 b199) b59
  exact u3x3 h.g45.c6439 (neg2 b262) (neg2 b153) b3

theorem d9320 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 6 ∨ ¬ v 36 ∨ v 66 ∨ v 312 ∨ v 308 ∨ v 305 ∨ v 235 ∨ v 163 ∨ v 25 ∨ v 240 ∨ v 309 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 49 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b19 : ¬ v 19 := u8x2 (d8735 v h) b235 (neg2 b51) b41 b66 (neg2 b43) b163 b127
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b310 : v 310 := u10x1 (d9141 v h) (neg2 b199) b19 b105 b309 b312 b308 b306 b305 b6
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

theorem d9321 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 66 ∨ v 312 ∨ v 308 ∨ v 305 ∨ v 235 ∨ v 163 ∨ v 25 ∨ ¬ v 26 ∨ v 240 ∨ v 309 ∨ ¬ v 18 ∨ ¬ v 51 ∨ v 132 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 49 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b6 : ¬ v 6 := u9x0 (d9319 v h) (neg2 b36) (neg2 b199) (neg2 b51) (neg2 b8) (neg2 b262) (neg2 b49) b59 b5
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b43 : ¬ v 43 := u18x0 (d9320 v h) b6 (neg2 b36) b66 b312 b308 b305 b235 b163 b25 b240 b309 (neg2 b18) (neg2 b51) (neg2 b8) (neg2 b262) (neg2 b49) b5
  have b35 : v 35 := u5x1 h.g36.c4687 b5 b43 (neg2 b199) b59
  have b27 : v 27 := u5x0 h.g37.c4793 b132 b43 (neg2 b199) b240
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b20 : v 20 := u5x0 h.g39.c5022 b127 b163 b52 b235
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b310 : v 310 := u10x1 (d9141 v h) (neg2 b199) b19 b105 b309 b312 b308 b306 b305 b6
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b54 : v 54 := u5x3 h.g42.c5645 b22 b38 b163 b235
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  exact u4x4 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49) (neg2 b54)

theorem d9322 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 344 ∨ v 372 ∨ ¬ v 60 ∨ v 36 ∨ v 308 ∨ v 305 ∨ v 235 ∨ v 163 ∨ v 25 ∨ ¬ v 26 ∨ v 240 ∨ ¬ v 18 ∨ ¬ v 51 ∨ v 7 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b20 : v 20 := u5x0 h.g39.c5022 b127 b163 b52 b235
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b28 : ¬ v 28 := u4x3 h.g4.c373 (neg2 b18) (neg2 b20) (neg2 b26)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b204 : ¬ v 204 := u7x0 (d9308 v h) b25 b36 b28 b153 b7 (neg2 b168)
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b41 : ¬ v 41 := u21x7 (d9303 v h) (neg2 b57) b342 b370 b344 b372 (neg2 b60) b306 b204 b308 b305 b369 b341 b77 (neg2 b26) b240 (neg2 b267) (neg2 b18) b132 (neg2 b8) (neg2 b49)
  exact u4x4 (d8038 v h) b204 b25 b41 b240

theorem d9323 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 344 ∨ v 372 ∨ v 36 ∨ v 316 ∨ ¬ v 267 ∨ v 25 ∨ ¬ v 26 ∨ v 240 ∨ ¬ v 18 ∨ ¬ v 51 ∨ v 132 ∨ ¬ v 168 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inl z))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b43 : v 43 := u5x2 h.g37.c4793 b27 b132 (neg2 b199) b240
  have b28 : v 28 := u10x0 (d9178 v h) b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25
  have b41 : ¬ v 41 := u4x0 h.g8.c702 (neg2 b43) (neg2 b49) (neg2 b51)
  have b20 : ¬ v 20 := u4x1 h.g4.c373 (neg2 b18) (neg2 b26) (neg2 b28)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  exact u3x3 h.g45.c6482 (neg2 b267) (neg2 b204) b20

theorem d9324 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 240 ∨ ¬ v 18 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b51 : v 51 := u7x0 (d9318 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b302 : ¬ v 302 := u3x0 h.g48.c6773 (neg2 b168) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b136 : ¬ v 136 := u9x0 (d9298 v h) b163 (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b304 : ¬ v 304 := u2x0 h.g48.c6785 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b36 : ¬ v 36 := u19x0 (d9321 v h) b66 b312 b308 b305 b235 b163 b25 (neg2 b26) b240 b309 (neg2 b18) (neg2 b51) b132 (neg2 b8) (neg2 b262) (neg2 b49) b59 b5
  have b225 : v 225 := u5x4 h.g38.c4917 b7 b36 (neg2 b168) b189
  have b60 : v 60 := u5x4 h.g38.c4919 b7 b36 (neg2 b168) b189
  have b372 : ¬ v 372 := u3x0 h.g54.c7349 (neg2 b225) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7117 (neg2 b225) b25
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b6 : ¬ v 6 := u20x0 (d9322 v h) b344 b372 (neg2 b60) b36 b308 b305 b235 b163 b25 (neg2 b26) b240 (neg2 b18) (neg2 b51) b7 (neg2 b262) (neg2 b168) (neg2 b49) b59 b127
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b27 : v 27 := u14x0 (d9323 v h) b344 b372 b36 b316 (neg2 b267) b25 (neg2 b26) b240 (neg2 b18) (neg2 b51) b132 (neg2 b168) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b20 : v 20 := u9x0 (d9304 v h) b368 b340 b11 b367 b339 b17 (neg2 b168) b5
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b3 : ¬ v 3 := u4x0 h.g4.c339 (neg2 b8) (neg2 b57) (neg2 b60)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : v 101 := u2x0 (d7933 v h) b102
  exact u2x2 h.g22.c3094 (neg2 b101) b69

theorem d9325 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 240 ∨ ¬ v 18 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b51 : v 51 := u7x0 (d9318 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u9x0 (d9324 v h) b240 (neg2 b18) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b36 : ¬ v 36 := u9x1 (d9319 v h) (neg2 b6) (neg2 b199) (neg2 b51) (neg2 b8) (neg2 b262) (neg2 b49) b59 b5
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u20x20 (d9313 v h) (neg2 b199) b310 b366 b338 b306 b19 b36 b28 b383 b327 b355 b153 b17 b7 (neg2 b8) (neg2 b158) (neg2 b168) (neg2 b49) (neg2 b2) (neg2 b1)

theorem d9326 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 189 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 19 ∨ v 17 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b367 : ¬ v 367 := u3x0 h.g54.c7308 (neg2 b189) b17
  have b339 : ¬ v 339 := u3x0 h.g51.c7076 (neg2 b189) b17
  have b311 : ¬ v 311 := u3x0 h.g49.c6844 (neg2 b189) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9327 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 19 ∨ v 199 ∨ v 25 ∨ v 240 ∨ ¬ v 18 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g34.c4305 b25 b132 (neg2 b189) b240
  have b235 : ¬ v 235 := u8x0 (d9326 v h) (neg2 b189) b310 b366 b338 b19 b17 b5
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9328 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 18 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b51 : v 51 := u7x0 (d9318 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b163 : v 163 := u9x0 (d9324 v h) b240 (neg2 b18) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b199 : ¬ v 199 := u9x0 (d9325 v h) b240 (neg2 b18) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u12x0 (d9327 v h) b310 b366 b338 b19 b199 b25 b240 (neg2 b18) b132 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b33 : ¬ v 33 := u4x0 h.g7.c646 (neg2 b35) (neg2 b49) (neg2 b51)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b204 : ¬ v 204 := u6x3 (d9120 v h) b36 b33 b189 (neg2 b168) b7
  have b225 : v 225 := u5x4 h.g38.c4914 b7 b36 b153 b52
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u7x0 (d9314 v h) (neg2 b41) (neg2 b26) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b235 : ¬ v 235 := u3x1 h.g46.c6556 (neg2 b276) b5
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9329 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 276 ∨ ¬ v 18 ∨ v 274 ∨ ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b136 : ¬ v 136 := u9x0 (d9298 v h) b163 (neg2 b199) (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d9330 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 163 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 8 ∨ ¬ v 262 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b199 : ¬ v 199 := u9x2 (d9319 v h) (neg2 b6) (neg2 b36) (neg2 b51) (neg2 b8) (neg2 b262) (neg2 b49) b59 b5
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b235 : ¬ v 235 := u8x0 (d9326 v h) (neg2 b189) b310 b366 b338 b19 b17 b5
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9331 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : v 51 := u7x0 (d9318 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b240 : v 240 := u8x0 (d9328 v h) (neg2 b18) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b163 : v 163 := u9x0 (d9329 v h) b276 (neg2 b18) b274 (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b52 : ¬ v 52 := u4x3 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51)
  have b36 : ¬ v 36 := u10x0 (d9330 v h) (neg2 b163) (neg2 b18) (neg2 b51) (neg2 b8) (neg2 b262) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  exact u5x5 h.g38.c4924 b7 b36 (neg2 b168) b52 (neg2 b240)

theorem d9332 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 19 ∨ ¬ v 21 ∨ v 61 ∨ ¬ v 136 ∨ ¬ v 199 ∨ ¬ v 235 ∨ v 132 ∨ ¬ v 158 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b41 : ¬ v 41 := u7x1 (d9314 v h) (neg2 b136) (neg2 b26) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b45 : v 45 := u5x2 h.g41.c5367 b29 b132 b53 b61
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  exact u4x4 h.g5.c435 (neg2 b19) (neg2 b21) (neg2 b43) (neg2 b45)

theorem d9333 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : ¬ v 7 := u7x0 (d9294 v h) (neg2 b158) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b51 : v 51 := u7x0 (d9318 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u7x0 (d9331 v h) (neg2 b262) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x0 (d9241 v h) (neg2 b199) b382 b354 b326 b93 b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b240 : v 240 := u12x0 (d9332 v h) (neg2 b19) (neg2 b21) b61 (neg2 b136) (neg2 b199) (neg2 b235) b132 (neg2 b158) (neg2 b49) (neg2 b2) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  have b20 : ¬ v 20 := u4x1 h.g4.c406 (neg2 b19) (neg2 b35) (neg2 b36)
  exact u5x5 h.g39.c5023 b20 b127 b163 b52 (neg2 b240)

theorem d9334 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 122 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b326 : v 326 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d8073 v h) (neg2 b326)
  have b58 : v 58 := u3x2 h.g50.c6970 (neg2 b326) (neg2 b122)
  exact u4x4 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57) (neg2 b58)

theorem d9335 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 262 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b326 : ¬ v 326 := u4x0 (d9334 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b354 : ¬ v 354 := u4x0 (d8775 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b382 : ¬ v 382 := u4x0 (d8773 v h) (neg2 b122) (neg2 b2) (neg2 b1)
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b93 : v 93 := u7x5 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b59
  have b57 : v 57 := u2x1 (d7931 v h) (neg2 b93)
  have b298 : v 298 := u4x1 h.g48.c6760 (neg2 b93) b299 b300
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  exact u3x3 h.g48.c6738 (neg2 b298) (neg2 b122) b58

theorem d9336 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 18 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u4x3 (d8011 v h) b17 b235 b199
  have b13 : v 13 := u9x1 (d8399 v h) (neg2 b2) (neg2 b1) (neg2 b41) b199 (neg2 b18) b73 b235 b5
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d9337 (v : Nat → Prop) (h : Inputs v) : v 212 ∨ v 312 ∨ v 310 ∨ v 306 ∨ ¬ v 235 ∨ v 309 ∨ v 305 ∨ ¬ v 163 ∨ v 379 ∨ v 295 ∨ v 351 ∨ ¬ v 3 ∨ v 50 ∨ ¬ v 49 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : ¬ v 212 := fun z => rejected (Or.inl z)
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b51 : v 51 := u7x6 (d9238 v h) (neg2 b235) b379 b295 b351 (neg2 b163) b90
  have b6 : v 6 := u3x2 h.g48.c6821 (neg2 b308) (neg2 b235)
  exact u4x4 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49) (neg2 b51)

theorem d9339 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 379 ∨ v 295 ∨ v 351 ∨ v 50 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  exact u7x7 (d9238 v h) (neg2 b235) b379 b295 b351 (neg2 b163) b90 b51

theorem d9340 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 27 ∨ v 204 ∨ ¬ v 235 ∨ v 132 ∨ ¬ v 18 ∨ v 262 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b25 : ¬ v 25 := u4x0 h.g6.c562 (neg2 b27) (neg2 b49) (neg2 b51)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u15x15 (d9337 v h) b212 b312 b310 b306 (neg2 b235) b309 b305 (neg2 b163) b379 b295 b351 (neg2 b3) b50 (neg2 b49) b105

theorem d9341 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ ¬ v 240 ∨ v 379 ∨ v 323 ∨ v 295 ∨ v 351 ∨ ¬ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : ¬ v 52 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9342 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b235 : v 235 := u5x0 (d9336 v h) (neg2 b18) b199 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b27 : v 27 := u5x0 h.g37.c4783 b132 (neg2 b163) b204 b59
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b240 : v 240 := u10x0 (d9340 v h) (neg2 b27) b204 (neg2 b235) b132 (neg2 b18) b262 (neg2 b49) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b19 : ¬ v 19 := u4x0 h.g5.c462 (neg2 b20) (neg2 b51) (neg2 b52)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9343 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 42 ∨ v 235 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d9344 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 11 ∨ v 28 ∨ ¬ v 27 ∨ v 8 ∨ v 52 ∨ v 7 ∨ v 41 ∨ ¬ v 42 ∨ v 90 ∨ v 240 ∨ v 274 ∨ v 305 ∨ v 273 ∨ ¬ v 168 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b165 : ¬ v 165 := u2x0 h.g26.c3532 b86
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b167 : v 167 := u5x4 h.g26.c3556 (neg2 b168) b164 b165 b166
  exact u3x3 h.g26.c3554 (neg2 b167) (neg2 b92) b52

theorem d9345 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 248 ∨ v 313 ∨ v 26 ∨ v 118 ∨ v 314 ∨ v 28 ∨ v 306 ∨ v 109 ∨ v 8 ∨ v 52 ∨ v 90 ∨ v 18 ∨ v 305 ∨ ¬ v 122 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b106 : v 106 := u4x2 (d9175 v h) b102 b110 b109
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b89 : ¬ v 89 := u3x1 h.g22.c3100 (neg2 b101) b50
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b91 : ¬ v 91 := u3x1 h.g22.c3182 (neg2 b111) b52
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  exact u3x3 h.g23.c3256 (neg2 b121) (neg2 b92) b50

theorem d9346 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 25 ∨ v 132 ∨ ¬ v 42 ∨ v 240 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b32 : ¬ v 32 := u4x3 h.g0.c63 (neg2 b1) (neg2 b15) (neg2 b25)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d9347 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 11 ∨ v 7 ∨ ¬ v 42 ∨ v 240 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b15 : ¬ v 15 := u8x0 (d9346 v h) (neg2 b25) b132 (neg2 b42) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  exact u5x5 h.g43.c6015 b31 b132 b47 b55 b240

theorem d9348 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 240 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : ¬ v 18 := u6x0 (d9342 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b35 : v 35 := u5x1 h.g36.c4681 b5 (neg2 b163) b51 b59
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b296 : ¬ v 296 := u3x0 h.g48.c6722 (neg2 b163) b51
  have b235 : ¬ v 235 := u8x1 (d9339 v h) b51 (neg2 b163) b379 b295 b351 b50 b105
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b36 : v 36 := u5x1 h.g39.c4995 b8 b158 b52 b230
  have b27 : v 27 := u5x0 h.g37.c4787 b132 (neg2 b163) b51 b240
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b26 : ¬ v 26 := u18x0 (d9344 v h) b11 b28 (neg2 b27) b8 b52 b7 b41 (neg2 b42) b90 b240 b274 b305 b273 (neg2 b168) b50 (neg2 b2) (neg2 b1)
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b25 : ¬ v 25 := u8x0 (d9347 v h) b11 b7 (neg2 b42) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b248 : v 248 := u16x1 (d9345 v h) (neg2 b204) b313 b26 b118 b314 b28 b306 b109 b8 b52 b90 b18 b305 (neg2 b122) b50
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  exact u3x3 h.g46.c6558 (neg2 b276) (neg2 b248) b11

theorem d9349 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 212 ∨ ¬ v 235 ∨ v 306 ∨ v 309 ∨ v 305 ∨ ¬ v 163 ∨ v 379 ∨ v 295 ∨ v 351 ∨ ¬ v 3 ∨ v 50 ∨ ¬ v 49 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  exact u15x15 (d9337 v h) b212 b312 b310 b306 (neg2 b235) b309 b305 (neg2 b163) b379 b295 b351 (neg2 b3) b50 (neg2 b49) b105

theorem d9350 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 235 ∨ v 240 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b51 : v 51 := u7x0 (d9348 v h) b240 (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b18 : ¬ v 18 := u6x0 (d9342 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b27 : v 27 := u5x0 h.g37.c4783 b132 (neg2 b163) b204 b59
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b25 : ¬ v 25 := u4x0 h.g6.c562 (neg2 b27) (neg2 b49) (neg2 b51)
  have b153 : ¬ v 153 := u3x1 h.g45.c6505 (neg2 b270) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b26 : v 26 := u5x0 h.g36.c4552 b132 b42 b50 b240
  have b230 : ¬ v 230 := u5x4 h.g35.c4472 b18 b127 b42 b50
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b33 : ¬ v 33 := u4x0 h.g7.c646 (neg2 b35) (neg2 b49) (neg2 b51)
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b279 : v 279 := u5x3 h.g46.c6594 (neg2 b69) b277 b278 b280
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b194 : ¬ v 194 := u3x1 h.g46.c6580 (neg2 b279) b4
  have b19 : v 19 := u14x0 (d9349 v h) b212 (neg2 b235) b306 b309 b305 (neg2 b163) b379 b295 b351 (neg2 b3) b50 (neg2 b49) b105
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b28 : ¬ v 28 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b27)
  have b8 : v 8 := u5x0 h.g38.c4989 b36 b158 b194 b230
  have b225 : v 225 := u5x4 h.g38.c4914 b7 b36 b153 b52
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b17 : ¬ v 17 := u4x0 h.g5.c450 (neg2 b19) (neg2 b49) (neg2 b51)
  have b114 : v 114 := u8x1 (d9229 v h) b78 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  exact u3x3 h.g23.c3204 (neg2 b114) (neg2 b74) b17

theorem d9352 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 20 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d9353 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 240 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b51 : v 51 := u7x0 (d9348 v h) b240 (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b18 : ¬ v 18 := u6x0 (d9342 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b7 : v 7 := u8x0 (d9350 v h) (neg2 b235) b240 (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b36 : v 36 := u5x1 h.g39.c4995 b8 b158 b52 b230
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b212 : v 212 := u14x1 (d9349 v h) b19 (neg2 b235) b306 b309 b305 (neg2 b163) b379 b295 b351 (neg2 b3) b50 (neg2 b49) b105
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u5x5 h.g42.c5564 b12 b38 b158 b54 b230

theorem d9354 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 230 ∨ ¬ v 17 ∨ v 158 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : v 36 := u5x1 h.g39.c4995 b8 b158 b52 b230
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  exact u5x5 h.g42.c5564 b12 b38 b158 b54 b230

theorem d9355 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 212 ∨ v 90 ∨ ¬ v 35 ∨ ¬ v 36 ∨ v 11 ∨ v 8 ∨ v 52 ∨ v 7 ∨ v 41 ∨ ¬ v 42 ∨ v 240 ∨ v 305 ∨ ¬ v 163 ∨ v 272 ∨ v 273 ∨ ¬ v 168 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b30 : ¬ v 30 := u4x1 h.g6.c543 (neg2 b26) (neg2 b42) (neg2 b46)
  have b271 : ¬ v 271 := u3x0 h.g46.c6517 (neg2 b212) b30
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  exact u18x18 (d9344 v h) (neg2 b26) b11 b28 (neg2 b27) b8 b52 b7 b41 (neg2 b42) b90 b240 b274 b305 b273 (neg2 b168) b50 (neg2 b2) (neg2 b1)

theorem d9356 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b18 : ¬ v 18 := u6x0 (d9342 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b302 : ¬ v 302 := u3x0 h.g48.c6772 (neg2 b163) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b51 : v 51 := u7x0 (d9348 v h) b240 (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b235 : ¬ v 235 := u7x0 (d9353 v h) b240 (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b7 : ¬ v 7 := u4x1 h.g0.c31 (neg2 b1) (neg2 b17) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b19 : ¬ v 19 := u4x1 h.g5.c450 (neg2 b17) (neg2 b49) (neg2 b51)
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b25 : ¬ v 25 := u8x0 (d9347 v h) b11 b7 (neg2 b42) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b204 : v 204 := u4x0 (d8038 v h) b25 b41 b240
  have b189 : ¬ v 189 := u4x3 (d8041 v h) b240 b25 b41
  have b36 : v 36 := u5x1 h.g39.c4995 b8 b158 b52 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b303 : ¬ v 303 := u3x0 h.g48.c6781 (neg2 b204) b7
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b304 : ¬ v 304 := u2x0 h.g48.c6785 b248
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b311 : v 311 := u5x3 h.g49.c6859 (neg2 b74) b309 b310 b312
  have b212 : v 212 := u2x1 h.g49.c6843 (neg2 b311)
  have b22 : ¬ v 22 := u7x0 (d9354 v h) b230 (neg2 b17) b158 (neg2 b20) (neg2 b3) (neg2 b49)
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b26 : ¬ v 26 := u21x0 (d9355 v h) (neg2 b46) (neg2 b212) b90 (neg2 b35) (neg2 b36) b11 b8 b52 b7 b41 (neg2 b42) b240 b305 (neg2 b163) b272 b273 (neg2 b168) b50 (neg2 b2) (neg2 b1)
  have b28 : v 28 := u16x6 (d9345 v h) (neg2 b204) b248 b313 b26 b118 b314 b306 b109 b8 b52 b90 b18 b305 (neg2 b122) b50
  have b27 : ¬ v 27 := u4x0 h.g6.c518 (neg2 b28) (neg2 b35) (neg2 b36)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g6.c523 (neg2 b28) (neg2 b29) (neg2 b36) (neg2 b37)

theorem d9357 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 17 ∨ v 7 ∨ ¬ v 52 ∨ ¬ v 240 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 379 ∨ v 295 ∨ v 351 ∨ ¬ v 168 ∨ v 50 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b19 : ¬ v 19 := u4x0 h.g5.c462 (neg2 b20) (neg2 b51) (neg2 b52)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b36 : v 36 := u5x1 h.g38.c4918 b7 (neg2 b168) b189 (neg2 b240)
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9358 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b262 : ¬ v 262 := u6x0 (d9333 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u6x0 (d9342 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u6x0 (d9356 v h) (neg2 b168) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b7 : ¬ v 7 := u4x1 h.g1.c143 (neg2 b1) (neg2 b49) (neg2 b52)
  have b17 : ¬ v 17 := u4x0 h.g5.c451 (neg2 b20) (neg2 b49) (neg2 b52)
  have b235 : ¬ v 235 := u14x0 (d9357 v h) b17 b7 (neg2 b52) (neg2 b240) (neg2 b20) (neg2 b163) b379 b295 b351 (neg2 b168) b50 b59 b5
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  exact u4x4 (d8011 v h) b17 b235 b199 b41

theorem d9359 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 19 ∨ ¬ v 172 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 235 ∨ ¬ v 199 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6840 (neg2 b172) b21
  have b366 : ¬ v 366 := u3x0 h.g54.c7304 (neg2 b172) b21
  have b338 : ¬ v 338 := u3x0 h.g51.c7072 (neg2 b172) b21
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9360 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 29 ∨ v 9 ∨ ¬ v 21 ∨ v 240 ∨ ¬ v 172 ∨ v 189 ∨ ¬ v 18 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b61 : v 61 := u5x4 h.g40.c5163 b9 b37 (neg2 b172) b189
  have b53 : v 53 := u5x3 h.g41.c5410 b29 b37 (neg2 b172) b240
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g9.c760 (neg2 b49) (neg2 b53) (neg2 b61)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9361 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 240 ∨ ¬ v 172 ∨ v 189 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 18 ∨ ¬ v 235 ∨ ¬ v 267 ∨ v 168 ∨ v 50 ∨ ¬ v 49 ∨ v 59 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b37 : v 37 := u11x0 (d9360 v h) b29 b9 (neg2 b21) b240 (neg2 b172) b189 (neg2 b18) (neg2 b267) (neg2 b49) b59
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b3 : ¬ v 3 := u4x0 h.g3.c312 (neg2 b10) (neg2 b49) (neg2 b53)
  have b33 : ¬ v 33 := u4x0 h.g7.c648 (neg2 b37) (neg2 b49) (neg2 b53)
  have b52 : ¬ v 52 := u4x2 h.g5.c467 (neg2 b20) (neg2 b21) (neg2 b53)
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  exact u5x5 h.g38.c4914 b7 b36 b153 b52 b225

theorem d9362 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 18 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b60 : v 60 := u5x4 h.g39.c5024 b20 b127 b163 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d9363 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 235 ∨ ¬ v 267 ∨ v 168 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b35 : v 35 := u9x0 (d9258 v h) b345 b317 b373 (neg2 b235) (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b225 : v 225 := u5x4 h.g40.c5161 b9 b37 (neg2 b172) b189
  have b61 : v 61 := u5x4 h.g40.c5163 b9 b37 (neg2 b172) b189
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b204 : v 204 := u4x1 (d8021 v h) b168 b25 (neg2 b225)
  have b314 : ¬ v 314 := u3x0 h.g49.c6873 (neg2 b172) b29
  have b342 : ¬ v 342 := u3x0 h.g52.c7105 (neg2 b172) b29
  have b370 : ¬ v 370 := u3x0 h.g54.c7337 (neg2 b172) b29
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9364 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 235 ∨ v 356 ∨ v 328 ∨ v 384 ∨ ¬ v 267 ∨ v 168 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u13x0 (d9363 v h) (neg2 b20) (neg2 b27) (neg2 b240) b7 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) b168 b50 (neg2 b2) (neg2 b1)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b44 : v 44 := u5x2 h.g38.c4927 b7 b36 b189 (neg2 b240)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  have b57 : v 57 := u5x0 (d8702 v h) (neg2 b153) b356 b328 b384
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b26 : v 26 := u5x0 h.g36.c4554 b132 b42 b50 b58
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26) (neg2 b27)

theorem d9365 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 36 ∨ v 204 ∨ ¬ v 27 ∨ ¬ v 240 ∨ v 132 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 235 ∨ ¬ v 267 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b57 : v 57 := u5x4 h.g34.c4286 b25 b132 b168 b204
  have b225 : ¬ v 225 := u3x1 h.g46.c6521 (neg2 b272) b25
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  have b8 : ¬ v 8 := u4x0 h.g3.c271 (neg2 b10) (neg2 b36) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b3 : ¬ v 3 := u4x0 h.g4.c340 (neg2 b10) (neg2 b57) (neg2 b61)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b35 : v 35 := u9x0 (d9258 v h) b345 b317 b373 (neg2 b235) (neg2 b199) (neg2 b158) (neg2 b2) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b6 : ¬ v 6 := u4x0 h.g3.c267 (neg2 b10) (neg2 b35) (neg2 b37)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d9366 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 58 ∨ v 204 ∨ ¬ v 27 ∨ v 132 ∨ ¬ v 172 ∨ v 189 ∨ ¬ v 18 ∨ v 168 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  have b37 : v 37 := u5x1 h.g40.c5163 b9 (neg2 b172) b189 b61
  have b29 : v 29 := u5x0 h.g41.c5343 b132 b168 b204 b61
  exact u4x4 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b35) (neg2 b37)

theorem d9368 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 19 ∨ ¬ v 35 ∨ ¬ v 58 ∨ v 204 ∨ ¬ v 27 ∨ ¬ v 18 ∨ v 168 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b30 : ¬ v 30 := u4x3 h.g4.c380 (neg2 b19) (neg2 b22) (neg2 b27)
  have b62 : ¬ v 62 := u4x3 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b58)
  exact u5x5 h.g42.c5722 b30 b38 b168 b204 b62

theorem d9369 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 274 ∨ ¬ v 262 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : v 274 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b11 : v 11 := u3x2 h.g46.c6542 (neg2 b274) (neg2 b176)
  exact u4x4 h.g0.c11 (neg2 b2) (neg2 b11) (neg2 b4) (neg2 b12)

theorem d9370 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 204 ∨ v 312 ∨ v 132 ∨ ¬ v 172 ∨ ¬ v 18 ∨ ¬ v 235 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b21 : ¬ v 21 := u11x0 (d9366 v h) (neg2 b35) (neg2 b58) b204 (neg2 b27) b132 (neg2 b172) b189 (neg2 b18) b168 (neg2 b2)
  have b310 : ¬ v 310 := u3x0 h.g49.c6840 (neg2 b172) b21
  have b19 : v 19 := u9x1 (d9359 v h) b21 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b22 : ¬ v 22 := u8x0 (d9368 v h) (neg2 b19) (neg2 b35) (neg2 b58) b204 (neg2 b27) (neg2 b18) b168
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b311 : ¬ v 311 := u2x0 h.g49.c6843 b212
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b68 : v 68 := u5x4 h.g12.c1349 b17 b21 b22 (neg2 b75)
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  exact u5x5 h.g29.c3755 (neg2 b199) b195 b196 b197 b198

theorem d9371 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b274 : v 274 := u9x3 (d9329 v h) b163 b276 (neg2 b18) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b7 : ¬ v 7 := u7x0 (d9362 v h) (neg2 b18) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : v 240 := u16x1 (d9361 v h) b7 (neg2 b172) b189 b365 b337 b309 (neg2 b18) (neg2 b235) (neg2 b267) b168 b50 (neg2 b49) b59 b5 (neg2 b2)
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b20 : ¬ v 20 := u15x0 (d9364 v h) (neg2 b27) (neg2 b240) b7 (neg2 b172) (neg2 b18) (neg2 b235) b356 b328 b384 (neg2 b267) b168 b50 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b58 : ¬ v 58 := u12x0 (d9370 v h) b204 b312 b132 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b36 : ¬ v 36 := u13x1 (d9365 v h) (neg2 b26) b204 (neg2 b27) (neg2 b240) b132 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) b168 (neg2 b2) (neg2 b1)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  exact u4x4 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57) (neg2 b61)

theorem d9372 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 26 ∨ v 132 ∨ v 240 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  exact u5x5 h.g41.c5347 b29 b132 b168 b53 b240

theorem d9373 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 122 ∨ v 51 ∨ ¬ v 33 ∨ ¬ v 225 ∨ ¬ v 19 ∨ v 306 ∨ ¬ v 204 ∨ ¬ v 20 ∨ ¬ v 35 ∨ v 57 ∨ v 194 ∨ v 230 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  exact u3x3 h.g48.c6814 (neg2 b307) (neg2 b204) b8

theorem d9374 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 10 ∨ v 306 ∨ v 9 ∨ v 345 ∨ v 317 ∨ v 373 ∨ v 189 ∨ ¬ v 26 ∨ v 7 ∨ ¬ v 20 ∨ v 240 ∨ ¬ v 35 ∨ v 153 ∨ v 57 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 194 ∨ ¬ v 58 ∨ v 230 ∨ ¬ v 235 ∨ ¬ v 199 ∨ v 168 ∨ v 50 ∨ ¬ v 49 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b33 : v 33 := u8x0 (d8378 v h) b374 b346 b318 (neg2 b225) b373 b345 b317
  have b51 : ¬ v 51 := u4x3 h.g7.c646 (neg2 b33) (neg2 b35) (neg2 b49)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b122 : ¬ v 122 := u8x0 (d9040 v h) b17 b381 b297 b353 b51 b50 b295
  have b3 : v 3 := u13x0 (d9373 v h) b122 b51 (neg2 b33) (neg2 b225) (neg2 b19) b306 (neg2 b204) (neg2 b20) (neg2 b35) b57 b194 b230
  have b53 : ¬ v 53 := u4x3 h.g3.c312 (neg2 b3) (neg2 b10) (neg2 b49)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  have b61 : v 61 := u5x4 h.g40.c5169 b9 b37 (neg2 b172) b53
  exact u4x4 h.g7.c598 (neg2 b26) (neg2 b29) (neg2 b58) (neg2 b61)

theorem d9375 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 26 ∨ v 132 ∨ v 240 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  exact u5x5 h.g43.c5997 b31 b132 b168 b55 b240

theorem d9376 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 95 ∨ v 337 ∨ v 281 ∨ v 93 ∨ v 310 ∨ v 282 ∨ v 338 ∨ ¬ v 58 ∨ ¬ v 235 ∨ ¬ v 199 ∨ v 59 ∨ v 105 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b95 : ¬ v 95 := fun z => rejected (Or.inr (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b62 : v 62 := u5x2 h.g21.c2918 b59 b73 b75 (neg2 b96)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  exact u4x4 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58) (neg2 b62)

theorem d9377 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 20 ∨ v 240 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 194 ∨ ¬ v 58 ∨ v 230 ∨ ¬ v 235 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b17 : v 17 := u27x0 (d9374 v h) (neg2 b10) b306 b9 b345 b317 b373 b189 (neg2 b26) b7 (neg2 b20) b240 (neg2 b35) b153 b57 b310 b338 b366 b194 (neg2 b58) b230 (neg2 b235) (neg2 b199) b168 b50 (neg2 b49) b5
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b19 : v 19 := u14x0 (d9376 v h) b95 b337 b281 b93 b310 b282 b338 (neg2 b58) (neg2 b235) (neg2 b199) b59 b105 (neg2 b2)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d9378 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 67 ∨ v 302 ∨ ¬ v 10 ∨ v 13 ∨ v 9 ∨ v 132 ∨ ¬ v 26 ∨ v 36 ∨ v 60 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 240 ∨ v 304 ∨ v 303 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b302 : ¬ v 302 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b304 : ¬ v 304 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b11 : ¬ v 11 := u8x0 (d9311 v h) (neg2 b41) (neg2 b26) b240 b132 (neg2 b49) (neg2 b2) (neg2 b1)
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b68 : ¬ v 68 := u5x4 h.g10.c946 b5 b9 b11 b13
  have b21 : ¬ v 21 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b20)
  have b301 : ¬ v 301 := u2x0 h.g48.c6761 b140
  have b66 : v 66 := u5x2 h.g12.c1328 b17 b21 b67 b68
  exact u5x5 h.g48.c6793 (neg2 b66) b301 b302 b303 b304

theorem d9379 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ ¬ v 204 ∨ ¬ v 26 ∨ v 36 ∨ ¬ v 19 ∨ v 60 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 240 ∨ v 194 ∨ v 230 ∨ ¬ v 235 ∨ ¬ v 267 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b332 : ¬ v 332 := u3x0 h.g51.c7020 (neg2 b235) b5
  have b304 : ¬ v 304 := u3x0 h.g48.c6788 (neg2 b235) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b329 : ¬ v 329 := u2x0 h.g50.c6993 b144
  have b348 : ¬ v 348 := u2x0 h.g52.c7150 b144
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b330 : ¬ v 330 := u3x0 (d8555 v h) (neg2 b274) (neg2 b262)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b302 : ¬ v 302 := u3x0 h.g48.c6774 (neg2 b172) b9
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b41 : ¬ v 41 := u18x0 (d9378 v h) b67 b302 (neg2 b10) b13 b9 b132 (neg2 b26) b36 b60 (neg2 b7) (neg2 b20) b240 b304 b303 (neg2 b49) (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u4x1 (d7984 v h) b230 b41 b194
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b44 : ¬ v 44 := u4x3 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b43)
  exact u5x5 h.g39.c5010 b8 b36 b44 (neg2 b204) b230

theorem d9380 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 20 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  exact u5x5 h.g40.c5268 b21 b127 b163 b53 b61

theorem d9382 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 235 ∨ ¬ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b44)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  exact u7x7 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199) (neg2 b235)

theorem d9383 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 240 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : ¬ v 18 := u7x0 (d9371 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b7 : v 7 := u16x0 (d9377 v h) (neg2 b20) b240 b310 b282 b338 b366 b194 (neg2 b58) b230 (neg2 b235) (neg2 b267) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b9 : ¬ v 9 := u8x0 (d9380 v h) (neg2 b7) (neg2 b20) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b44 : ¬ v 44 := u7x0 (d9382 v h) (neg2 b19) (neg2 b7) (neg2 b20) (neg2 b235) (neg2 b199) (neg2 b1)
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g19.c2493 b50 b69 b70 b71 b72

theorem d9384 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : ¬ v 18 := u7x0 (d9371 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u8x0 (d9383 v h) b240 (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  exact u5x5 h.g39.c5024 b20 b127 b163 b52 b60

theorem d9385 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 19 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 235 ∨ ¬ v 199 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9386 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 58 ∨ v 163 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b23 : ¬ v 23 := u4x3 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  exact u5x5 h.g43.c5918 b23 b127 b163 b55 b63

theorem d9387 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 20 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b240 : v 240 := u7x0 (d9384 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : ¬ v 18 := u7x0 (d9371 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b17 : v 17 := u8x0 (d9385 v h) b19 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b13 : ¬ v 13 := u7x0 (d9386 v h) (neg2 b17) (neg2 b58) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b102 : ¬ v 102 := u3x0 h.g22.c3104 (neg2 b74) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b62 : v 62 := u5x2 h.g21.c2917 b59 b73 b75 b76
  exact u4x4 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58) (neg2 b62)

theorem d9388 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ ¬ v 20 ∨ ¬ v 240 ∨ v 153 ∨ v 57 ∨ v 163 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b52 : v 52 := u5x3 h.g38.c4915 b7 b36 b153 (neg2 b240)
  have b17 : v 17 := u4x1 (d7998 v h) (neg2 b189) b57 b163
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d9389 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u7x0 (d9384 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b18 : ¬ v 18 := u7x0 (d9371 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b19 : v 19 := u8x0 (d9387 v h) (neg2 b20) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b7 : v 7 := u8x0 (d9388 v h) b36 (neg2 b20) (neg2 b240) b153 b57 b163 (neg2 b49)
  have b44 : ¬ v 44 := u7x0 (d9382 v h) (neg2 b19) (neg2 b7) (neg2 b20) (neg2 b235) (neg2 b199) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g19.c2493 b50 b69 b70 b71 b72

theorem d9390 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 196 ∨ v 381 ∨ v 353 ∨ v 312 ∨ v 340 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 58 ∨ ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b353 : ¬ v 353 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b17 : v 17 := u8x0 (d9385 v h) b19 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b13 : ¬ v 13 := u7x0 (d9386 v h) (neg2 b17) (neg2 b58) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b76 : ¬ v 76 := u3x1 h.g29.c3750 (neg2 b198) b19
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b379 : v 379 := u4x1 h.g55.c7431 (neg2 b92) b380 b381
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b54 : v 54 := u3x2 h.g55.c7413 (neg2 b379) (neg2 b140)
  exact u4x4 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49) (neg2 b54)

theorem d9391 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 132 ∨ ¬ v 25 ∨ v 204 ∨ ¬ v 267 ∨ v 168 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5343 b29 b132 b168 b204 b61

theorem d9392 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 36 ∨ v 122 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 52 ∨ ¬ v 240 ∨ ¬ v 35 ∨ v 194 ∨ v 230 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b44 : ¬ v 44 := u4x1 h.g8.c703 (neg2 b41) (neg2 b49) (neg2 b52)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b8 : v 8 := u5x0 h.g38.c4954 b122 b44 b194 (neg2 b240)
  have b6 : v 6 := u5x0 h.g37.c4715 b122 b43 b51 b230
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9393 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 122 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 52 ∨ ¬ v 240 ∨ ¬ v 35 ∨ v 194 ∨ v 230 ∨ ¬ v 235 ∨ ¬ v 199 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b41 : ¬ v 41 := u11x0 (d9392 v h) (neg2 b36) b122 (neg2 b27) (neg2 b25) (neg2 b52) (neg2 b240) (neg2 b35) b194 b230 (neg2 b49)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b3 : v 3 := u4x1 (d7984 v h) b230 b41 b194
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b8 : ¬ v 8 := u4x1 h.g3.c311 (neg2 b3) (neg2 b49) (neg2 b52)
  have b44 : ¬ v 44 := u4x3 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43)
  exact u5x5 h.g38.c4954 b8 b122 b44 b194 (neg2 b240)

theorem d9394 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : ¬ v 18 := u7x0 (d9371 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b58 : v 58 := u5x4 h.g35.c4455 b18 b127 b163 b50
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b240 : v 240 := u7x0 (d9384 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u7x0 (d9389 v h) (neg2 b235) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b7 : ¬ v 7 := u4x1 h.g1.c143 (neg2 b1) (neg2 b49) (neg2 b52)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d8328 v h) b50 b51 b105
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b297 : ¬ v 297 := u3x0 h.g48.c6730 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b19 : v 19 := u15x0 (d9390 v h) b196 b381 b353 b312 b340 b310 b338 b366 (neg2 b58) (neg2 b235) b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x0 h.g4.c366 (neg2 b19) (neg2 b25) (neg2 b27)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b9 : ¬ v 9 := u9x0 (d9391 v h) b132 (neg2 b25) b204 (neg2 b267) b168 b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b122 : ¬ v 122 := u8x0 (d9040 v h) b17 b381 b297 b353 b51 b50 b295
  have b36 : ¬ v 36 := u12x0 (d9393 v h) b122 (neg2 b27) (neg2 b25) (neg2 b52) (neg2 b240) (neg2 b35) b194 b230 (neg2 b235) (neg2 b199) (neg2 b49)
  exact u5x5 h.g38.c4909 b7 b36 b153 b189 (neg2 b240)

theorem d9395 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 235 ∨ v 163 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  exact u5x5 h.g44.c6241 b24 b127 b163 b56 b235

theorem d9396 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b235 : ¬ v 235 := u6x0 (d9394 v h) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u5x0 h.g35.c4462 b127 (neg2 b158) b50 b235
  have b11 : ¬ v 11 := u8x0 (d8624 v h) (neg2 b18) (neg2 b49) (neg2 b1) (neg2 b2) b235 b163 b127
  have b7 : ¬ v 7 := u7x0 (d9362 v h) (neg2 b18) b163 (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u6x0 (d9395 v h) b235 b163 (neg2 b49) (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x1 (d7924 v h) b11 b7 b15
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d9397 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 240 ∨ v 276 ∨ v 274 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4534 b132 b168 b50 b240
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d9398 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 18 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  exact u7x7 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93 b59

theorem d9399 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 240 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u8x0 (d9397 v h) b240 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b204 : v 204 := u4x2 (d8020 v h) b240 b168 b25
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b280 : ¬ v 280 := u3x0 h.g46.c6589 (neg2 b235) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  exact u5x5 h.g19.c2493 b50 b69 b70 b71 b72

theorem d9400 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 158 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d9401 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 368 ∨ v 340 ∨ v 312 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 20 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9402 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 78 ∨ v 344 ∨ v 288 ∨ v 372 ∨ v 36 ∨ v 285 ∨ v 369 ∨ v 341 ∨ v 370 ∨ v 286 ∨ v 342 ∨ v 26 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b287 : ¬ v 287 := u3x0 h.g47.c6646 (neg2 b194) b26
  have b371 : ¬ v 371 := u3x0 h.g54.c7342 (neg2 b194) b26
  have b343 : ¬ v 343 := u3x0 h.g52.c7110 (neg2 b194) b26
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g16.c2005 b36 b77 b78 b79 b80

theorem d9403 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 208 ∨ v 382 ∨ v 93 ∨ v 160 ∨ ¬ v 8 ∨ ¬ v 60 ∨ v 94 ∨ v 3 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b234 : v 234 := u5x4 h.g31.c3987 (neg2 b235) b231 b232 b233
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b384 : v 384 := u4x3 h.g56.c7456 (neg2 b96) b382 b383
  have b68 : ¬ v 68 := u3x1 h.g31.c3980 (neg2 b234) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b61 : v 61 := u3x2 h.g56.c7453 (neg2 b384) (neg2 b208)
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b10 : ¬ v 10 := u4x1 h.g4.c355 (neg2 b8) (neg2 b60) (neg2 b61)
  exact u5x5 h.g10.c1093 b3 b10 (neg2 b70) b67 b68

theorem d9404 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 382 ∨ v 354 ∨ v 93 ∨ v 160 ∨ ¬ v 8 ∨ ¬ v 60 ∨ v 94 ∨ v 3 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b94 : ¬ v 94 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b95 : v 95 := u13x0 (d9403 v h) (neg2 b208) b382 b93 b160 (neg2 b8) (neg2 b60) b94 b3 (neg2 b235) (neg2 b163) b59 b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b61 : v 61 := u3x2 h.g53.c7221 (neg2 b356) (neg2 b208)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b10 : ¬ v 10 := u4x1 h.g4.c355 (neg2 b8) (neg2 b60) (neg2 b61)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  exact u5x5 h.g10.c1090 b3 b10 b66 b14 b68

theorem d9405 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 58 ∨ v 240 ∨ ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u8x0 (d9399 v h) b240 (neg2 b235) (neg2 b163) b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u8x0 (d9397 v h) b240 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b25 : v 25 := u4x3 (d8020 v h) b240 b168 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b323 : ¬ v 323 := u3x0 h.g50.c6947 (neg2 b132) b52
  have b295 : ¬ v 295 := u3x0 h.g48.c6715 (neg2 b132) b52
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b34 : v 34 := u5x1 h.g36.c4597 b26 (neg2 b158) b50 b240
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b27 : ¬ v 27 := u4x1 h.g6.c562 (neg2 b25) (neg2 b49) (neg2 b51)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b194 : ¬ v 194 := u13x0 (d9402 v h) b78 b344 b288 b372 b36 b285 b369 b341 b370 b286 b342 b26
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  have b8 : v 8 := u5x0 h.g38.c4953 b122 b44 b194 b230
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b275 : ¬ v 275 := u14x0 (d9404 v h) b382 b354 b93 b160 (neg2 b8) (neg2 b60) b94 b3 (neg2 b7) (neg2 b235) (neg2 b163) b59 b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b29 : v 29 := u5x0 h.g41.c5368 (neg2 b136) b168 b204 b240
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d9406 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 204 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 20 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  exact u12x12 (d9401 v h) (neg2 b204) b368 b340 b312 b310 b366 b338 b365 b337 b309 b20 b5

theorem d9407 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 204 ∨ ¬ v 18 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g13.c1436 b20 b77 b78 b79 b80

theorem d9408 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 18 ∨ ¬ v 158 ∨ ¬ v 7 ∨ v 240 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b26 : ¬ v 26 := u8x0 (d9407 v h) (neg2 b204) (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  exact u5x5 h.g36.c4597 b26 b34 (neg2 b158) b50 b240

theorem d9409 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b7 : v 7 := u8x0 (d9397 v h) b240 b276 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u8x0 (d9399 v h) b240 (neg2 b235) (neg2 b163) b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u10x0 (d9408 v h) (neg2 b18) (neg2 b158) (neg2 b7) b240 (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u8x1 (d9405 v h) b204 b240 (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b44 : v 44 := u5x2 h.g39.c5036 b20 b127 b199 b60
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d9410 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 262 ∨ ¬ v 266 ∨ ¬ v 18 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b22 : v 22 := u3x2 h.g45.c6476 (neg2 b266) (neg2 b176)
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d9411 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 306 ∨ v 307 ∨ v 308 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b102 : v 102 := u2x1 (d7933 v h) b101
  exact u2x2 h.g22.c3102 (neg2 b102) b70

theorem d9412 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 20 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b240 : v 240 := u6x0 (d9409 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  exact u5x5 h.g19.c2547 b50 b53 b70 b71 b72

theorem d9413 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 7 ∨ v 276 ∨ v 274 ∨ v 270 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d9414 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : v 240 := u6x0 (d9409 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u8x1 (d9412 v h) (neg2 b158) b7 (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b323 : ¬ v 323 := u3x0 h.g50.c6948 (neg2 b136) b53
  have b51 : ¬ v 51 := u4x3 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b49)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b89 : v 89 := u9x4 (d9000 v h) (neg2 b163) b379 b351 b323 b381 b325 b353 b51
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g19.c2520 b50 (neg2 b89) b70 b71 b72

theorem d9415 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 58 ∨ ¬ v 18 ∨ ¬ v 7 ∨ ¬ v 235 ∨ ¬ v 163 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b26 : ¬ v 26 := u8x0 (d9407 v h) (neg2 b204) (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b34 : v 34 := u6x2 (d8850 v h) b50 b58 b20 b26 b265
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d9416 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u6x0 (d9414 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b240 : v 240 := u6x0 (d9409 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : ¬ v 204 := u9x0 (d9415 v h) b58 (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b323 : ¬ v 323 := u3x0 h.g50.c6947 (neg2 b132) b52
  have b295 : ¬ v 295 := u3x0 h.g48.c6715 (neg2 b132) b52
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9417 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b240 : v 240 := u6x0 (d9409 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u6x0 (d9414 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u6x0 (d9416 v h) (neg2 b235) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b69 : ¬ v 69 := u5x0 h.g46.c6594 b277 b278 b279 b280
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g19.c2493 b50 b69 b70 b71 b72

theorem d9418 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b235 : ¬ v 235 := u5x0 (d9417 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4786 b132 (neg2 b163) (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b17 : ¬ v 17 := u7x2 (d8540 v h) (neg2 b1) (neg2 b2) b235 (neg2 b49) (neg2 b158) b127
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b276 : v 276 := u8x2 (d9397 v h) b7 b240 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b252 : ¬ v 252 := u3x1 h.g46.c6559 (neg2 b276) b13
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b351 : ¬ v 351 := u2x0 h.g53.c7175 b144
  have b354 : ¬ v 354 := u2x0 h.g53.c7200 b144
  have b340 : ¬ v 340 := u2x0 h.g51.c7083 b252
  have b353 : ¬ v 353 := u2x0 h.g53.c7191 b252
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b197 : ¬ v 197 := u2x0 h.g28.c3739 b91
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b94 : ¬ v 94 := u3x1 h.g22.c3142 (neg2 b106) b59
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3754 (neg2 b198) (neg2 b96) b59

theorem d9419 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : ¬ v 235 := u5x0 (d9417 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b240 : v 240 := u7x0 (d9418 v h) b7 (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d9422 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  exact u5x5 h.g42.c5609 b22 b127 b46 b54 b235

theorem d9423 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 196 ∨ v 312 ∨ ¬ v 244 ∨ v 311 ∨ v 241 ∨ v 309 ∨ ¬ v 199 ∨ ¬ v 163 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b96 : ¬ v 96 := u3x1 h.g29.c3754 (neg2 b198) b59
  exact u2x2 h.g32.c4037 (neg2 b243) b96

theorem d9424 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 240 ∨ ¬ v 35 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 168 ∨ v 50 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b26 : v 26 := u5x0 h.g36.c4588 b34 b168 b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9425 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 311 ∨ v 19 ∨ v 11 ∨ v 309 ∨ ¬ v 199 ∨ v 324 ∨ ¬ v 163 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b196 : v 196 := u11x1 (d9423 v h) b19 b312 (neg2 b244) b311 b241 b309 (neg2 b199) (neg2 b163) b59 b5
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  exact u2x2 h.g28.c3731 (neg2 b196) b90

theorem d9426 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 7 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d9427 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 276 ∨ v 11 ∨ v 309 ∨ ¬ v 199 ∨ v 324 ∨ ¬ v 163 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u10x10 (d9425 v h) (neg2 b276) b311 b19 b11 b309 (neg2 b199) b324 (neg2 b163) b59 b5

theorem d9428 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 272 ∨ ¬ v 19 ∨ ¬ v 199 ∨ ¬ v 18 ∨ v 270 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9430 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 240 ∨ ¬ v 19 ∨ v 316 ∨ v 313 ∨ ¬ v 7 ∨ ¬ v 199 ∨ ¬ v 18 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9431 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : ¬ v 235 := u5x0 (d9417 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b18 : v 18 := u6x1 (d9398 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u7x2 (d8540 v h) (neg2 b1) (neg2 b2) b235 (neg2 b49) (neg2 b158) b127
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b35 : v 35 := u5x1 h.g36.c4678 b5 (neg2 b163) (neg2 b199) b59
  have b7 : v 7 := u6x0 (d9419 v h) (neg2 b158) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b11 : ¬ v 11 := u7x0 (d9422 v h) (neg2 b7) (neg2 b18) b235 (neg2 b49) (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b9 : ¬ v 9 := u7x0 (d9426 v h) (neg2 b7) (neg2 b18) b235 (neg2 b49) (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b19 : v 19 := u9x0 (d9427 v h) (neg2 b276) b11 b309 (neg2 b199) b324 (neg2 b163) b59 b5
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b240 : v 240 := u9x1 (d9424 v h) (neg2 b19) (neg2 b35) (neg2 b199) (neg2 b18) b168 b50 (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u11x0 (d9430 v h) (neg2 b240) (neg2 b19) b316 b313 (neg2 b7) (neg2 b199) (neg2 b18) (neg2 b163) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u6x1 (d8850 v h) b50 b34 b20 b26 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  exact u7x7 (d9241 v h) (neg2 b163) (neg2 b199) b382 b354 b326 b93 b59

theorem d9432 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 11 ∨ ¬ v 42 ∨ v 262 ∨ v 274 ∨ v 168 ∨ ¬ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : v 276 := u5x2 (d9413 v h) b262 b7 b274 b270
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b15 : v 15 := u4x3 (d7897 v h) b11 b13 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  exact u5x5 h.g45.c6340 b32 b132 b48 b56 b240

theorem d9433 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b168 : ¬ v 168 := u5x0 (d9358 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u5x0 (d9396 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b235 : ¬ v 235 := u5x0 (d9417 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b158 : ¬ v 158 := u5x0 (d9431 v h) (neg2 b49) b59 (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b199 : ¬ v 199 := u5x0 (d9335 v h) b262 b59 (neg2 b2) (neg2 b1)
  have b18 : ¬ v 18 := u5x1 (d9336 v h) b235 b199 (neg2 b2) (neg2 b1)
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b17 : v 17 := u4x0 (d8011 v h) b235 b199 b41
  have b11 : ¬ v 11 := u7x0 (d9343 v h) (neg2 b17) (neg2 b42) b235 b199 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u9x0 (d9432 v h) b11 (neg2 b42) b262 b274 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  exact u5x5 h.g39.c5034 b20 b127 b44 b199 b235

theorem d9434 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 327 ∨ v 383 ∨ v 355 ∨ ¬ v 199 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inl z))
  have b383 : ¬ v 383 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d9435 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 27 ∨ v 168 ∨ ¬ v 172 ∨ v 356 ∨ v 328 ∨ v 384 ∨ v 163 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4545 b132 (neg2 b158) b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b240 : v 240 := u4x1 (d8026 v h) b168 b25 b49
  have b20 : ¬ v 20 := u15x0 (d9364 v h) (neg2 b27) (neg2 b240) b7 (neg2 b172) (neg2 b18) (neg2 b235) b356 b328 b384 (neg2 b267) b168 b50 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b36 : ¬ v 36 := u13x1 (d9365 v h) (neg2 b26) b204 (neg2 b27) (neg2 b240) b132 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) b168 (neg2 b2) (neg2 b1)
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  exact u4x4 h.g4.c340 (neg2 b3) (neg2 b10) (neg2 b57) (neg2 b61)

theorem d9436 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 204 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 27 ∨ ¬ v 172 ∨ v 275 ∨ v 189 ∨ v 225 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b29 : v 29 := u5x0 h.g41.c5356 b132 (neg2 b172) b53 b240
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b35 : ¬ v 35 := u4x2 h.g6.c519 (neg2 b27) (neg2 b29) (neg2 b37)
  have b153 : v 153 := u5x2 h.g38.c4908 b7 b36 b189 b225
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  exact u11x11 (d8652 v h) (neg2 b235) (neg2 b2) (neg2 b153) (neg2 b158) b374 b346 b318 b290 b275 b35 b5

theorem d9437 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 50 ∨ ¬ v 27 ∨ v 168 ∨ ¬ v 172 ∨ v 122 ∨ ¬ v 267 ∨ v 225 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b21 : ¬ v 21 := u16x0 (d9436 v h) (neg2 b20) (neg2 b204) b240 (neg2 b50) (neg2 b27) (neg2 b172) b275 b189 b225 (neg2 b18) b7 (neg2 b235) (neg2 b158) b5 (neg2 b2)
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b19 : v 19 := u9x1 (d9359 v h) b21 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b153 : v 153 := u5x2 h.g38.c4908 b7 b36 b189 b225
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b44 : v 44 := u5x2 h.g38.c4926 b7 b36 b189 b225
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b230 : ¬ v 230 := u9x0 (d9223 v h) b374 b346 b290 b318 b34 (neg2 b158) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x2 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b44)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u5x5 h.g37.c4715 b6 b122 b43 b51 b230

theorem d9438 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 172 ∨ v 189 ∨ v 225 ∨ ¬ v 18 ∨ v 7 ∨ v 49 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b53 : ¬ v 53 := u4x3 h.g5.c458 (neg2 b18) (neg2 b21) (neg2 b50)
  have b37 : v 37 := u5x1 h.g40.c5161 b9 (neg2 b172) b189 b225
  have b324 : ¬ v 324 := u3x0 h.g50.c6956 (neg2 b172) b53
  have b380 : ¬ v 380 := u3x0 h.g55.c7420 (neg2 b172) b53
  have b352 : ¬ v 352 := u3x0 h.g53.c7188 (neg2 b172) b53
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b90 : ¬ v 90 := u4x0 h.g50.c6967 b323 b324 b325
  have b296 : v 296 := u9x2 (d8957 v h) (neg2 b240) b352 b380 b379 b351 b90 b52 b295
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  exact u3x3 h.g48.c6720 (neg2 b296) (neg2 b153) b49

theorem d9439 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 240 ∨ ¬ v 50 ∨ ¬ v 172 ∨ v 189 ∨ ¬ v 199 ∨ v 225 ∨ v 365 ∨ v 337 ∨ v 309 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ v 49 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b21 : ¬ v 21 := u11x0 (d9438 v h) (neg2 b20) (neg2 b240) (neg2 b50) (neg2 b172) b189 b225 (neg2 b18) b7 b49 (neg2 b2)
  have b19 : v 19 := u9x1 (d9359 v h) b21 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b296 : ¬ v 296 := u3x0 h.g48.c6720 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9440 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b136 : ¬ v 136 := u10x0 (d9434 v h) b327 b383 b355 (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b50 : v 50 := u15x0 (d9435 v h) (neg2 b27) b168 (neg2 b172) b356 b328 b384 b163 (neg2 b18) b7 (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u15x0 (d9437 v h) (neg2 b50) (neg2 b27) b168 (neg2 b172) b122 (neg2 b267) b225 (neg2 b18) b7 (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u16x0 (d9439 v h) (neg2 b240) (neg2 b50) (neg2 b172) b189 (neg2 b199) b225 b365 b337 b309 (neg2 b18) b7 (neg2 b235) b49 b5 (neg2 b2)
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b36 : ¬ v 36 := u13x1 (d9365 v h) (neg2 b26) b204 (neg2 b27) (neg2 b240) b132 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) b168 (neg2 b2) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b282 : ¬ v 282 := u3x0 h.g46.c6604 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  exact u15x15 (d8971 v h) (neg2 b240) b310 b282 b338 b366 b367 b339 b311 b283 b365 b337 b309 b51 b20 b281

theorem d9441 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 52 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 168 ∨ v 230 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b8 : v 8 := u5x0 h.g38.c4950 b122 (neg2 b168) b52 b230
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  exact u3x3 h.g45.c6440 (neg2 b262) (neg2 b163) b6

theorem d9442 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 275 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 240 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b48 : ¬ v 48 := u4x3 h.g1.c119 (neg2 b1) (neg2 b15) (neg2 b41)
  exact u5x5 h.g44.c6337 b32 b132 b48 (neg2 b220) b240

theorem d9443 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 204 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 240 ∨ v 132 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d9444 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 368 ∨ v 366 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 240 ∨ v 365 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inl z))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b220 : ¬ v 220 := u8x0 (d9442 v h) (neg2 b275) (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b367 : ¬ v 367 := u2x0 h.g54.c7307 b220
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b11 : ¬ v 11 := u8x0 (d9443 v h) b204 (neg2 b41) (neg2 b26) b240 b132 (neg2 b2) (neg2 b1)
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b47 : ¬ v 47 := u4x3 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41)
  exact u5x5 h.g43.c6009 b31 b132 b47 b204 b240

theorem d9445 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 26 ∨ v 240 ∨ v 225 ∨ v 153 ∨ ¬ v 163 ∨ v 17 ∨ v 7 ∨ ¬ v 235 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4675 b5 (neg2 b163) b189 b59
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b275 : ¬ v 275 := u10x0 (d9444 v h) b368 b366 (neg2 b41) (neg2 b26) b240 b365 b7 (neg2 b2) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b261 : ¬ v 261 := u2x1 (d7648 v h) (neg2 b273)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9446 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 50 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b163 : v 163 := u8x0 (d9440 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b19 : v 19 := u12x0 (d9445 v h) (neg2 b26) b240 b225 b153 (neg2 b163) b17 b7 (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b52 : ¬ v 52 := u4x3 h.g5.c462 (neg2 b19) (neg2 b20) (neg2 b51)
  exact u5x5 h.g38.c4923 b7 b36 (neg2 b168) b52 b225

theorem d9447 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 52 ∨ ¬ v 240 ∨ v 50 ∨ v 199 ∨ ¬ v 163 ∨ v 17 ∨ v 7 ∨ ¬ v 235 ∨ v 379 ∨ v 351 ∨ v 295 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b20 : ¬ v 20 := u14x5 (d9357 v h) (neg2 b235) b17 b7 (neg2 b52) (neg2 b240) (neg2 b163) b379 b295 b351 (neg2 b168) b50 b59 b5
  exact u5x5 h.g39.c5026 b20 b127 (neg2 b168) b199 (neg2 b240)

theorem d9448 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 163 ∨ v 17 ∨ ¬ v 235 ∨ v 59 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b189 : v 189 := u5x3 h.g36.c4675 b5 b35 (neg2 b163) b59
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u8x8 (d9326 v h) (neg2 b235) (neg2 b189) b310 b366 b338 b19 b17 b5

theorem d9449 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u8x0 (d9440 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u9x0 (d9446 v h) b50 (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u8x2 (d9032 v h) (neg2 b158) (neg2 b240) b379 b351 b323 b50 b295
  have b168 : ¬ v 168 := u14x0 (d9447 v h) (neg2 b52) (neg2 b240) b50 b199 (neg2 b163) b17 b7 (neg2 b235) b379 b351 b295 b59 b5
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b204 : ¬ v 204 := u5x3 h.g38.c4912 b7 b36 b153 (neg2 b240)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d9450 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 240 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u8x0 (d9449 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b163 : v 163 := u8x0 (d9440 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4914 b7 b153 b52 b225
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b26 : ¬ v 26 := u12x1 (d9445 v h) b19 b240 b225 b153 (neg2 b163) b17 b7 (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d9451 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : v 50 := u8x0 (d9449 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u8x0 (d9440 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u9x0 (d9450 v h) b240 (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5374 b29 (neg2 b136) b168 b53 b240

theorem d9452 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 240 ∨ ¬ v 50 ∨ v 199 ∨ ¬ v 18 ∨ v 49 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b20 : v 20 := u5x0 h.g39.c5026 b127 (neg2 b168) b199 (neg2 b240)
  exact u4x4 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50) (neg2 b52)

theorem d9453 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 44 ∨ v 71 ∨ v 72 ∨ v 70 ∨ ¬ v 36 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b44)
  have b37 : v 37 := u5x1 h.g16.c1897 b34 b70 b71 b72
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  exact u4x4 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44) (neg2 b45)

theorem d9454 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b163 : v 163 := u8x0 (d9440 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : ¬ v 199 := u7x0 (d9400 v h) (neg2 b158) (neg2 b235) (neg2 b163) b59 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b50 : v 50 := u8x0 (d9449 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u8x0 (d9451 v h) (neg2 b18) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u7x0 (d9452 v h) (neg2 b240) (neg2 b50) b199 (neg2 b18) b49 b127
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9413 v h) b7 b276 b274 b270
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4912 b7 b153 (neg2 b204) (neg2 b240)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b280 : ¬ v 280 := u3x0 h.g46.c6590 (neg2 b240) b8
  have b363 : ¬ v 363 := u3x0 h.g54.c7278 (neg2 b204) b8
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b335 : ¬ v 335 := u3x0 h.g51.c7046 (neg2 b204) b8
  have b279 : ¬ v 279 := u3x0 h.g46.c6582 (neg2 b204) b8
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b3 : v 3 := u4x0 (d9411 v h) b306 b307 b308
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6572 (neg2 b158) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b361 : ¬ v 361 := u3x0 h.g54.c7263 (neg2 b136) b10
  have b333 : ¬ v 333 := u3x0 h.g51.c7031 (neg2 b136) b10
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b69 : v 69 := u4x0 h.g10.c1029 b70 b71 b72
  have b277 : v 277 := u5x1 h.g46.c6594 (neg2 b69) b278 b279 b280
  have b122 : ¬ v 122 := u3x1 h.g46.c6564 (neg2 b277) b4
  have b44 : v 44 := u5x2 h.g38.c4957 b8 b122 (neg2 b204) (neg2 b240)
  have b20 : ¬ v 20 := u7x0 (d9453 v h) (neg2 b44) b71 b72 b70 (neg2 b36) (neg2 b18)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b353 : ¬ v 353 := u3x0 h.g53.c7194 (neg2 b235) b51
  have b325 : ¬ v 325 := u3x0 h.g50.c6962 (neg2 b235) b51
  have b381 : ¬ v 381 := u3x0 h.g55.c7426 (neg2 b235) b51
  exact u9x9 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353 b51

theorem d9455 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 240 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b153 : ¬ v 153 := u5x1 (d8702 v h) b57 b356 b328 b384
  have b41 : v 41 := u4x2 (d8046 v h) b25 b57 b49
  have b168 : v 168 := u4x0 (d8026 v h) b240 b25 b49
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b274 : ¬ v 274 := u3x0 h.g46.c6541 (neg2 b168) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b26)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b309 : ¬ v 309 := u3x0 h.g49.c6832 (neg2 b136) b21
  have b204 : v 204 := u5x3 h.g41.c5359 b29 b132 b45 b240
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  exact u4x4 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35) (neg2 b36)

theorem d9456 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 50 ∨ ¬ v 199 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b50)
  have b61 : ¬ v 61 := u7x0 (d9295 v h) (neg2 b9) (neg2 b199) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5295 (neg2 b136) b163 b53 b61
  have b17 : ¬ v 17 := u4x2 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b21)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  exact u10x10 (d9434 v h) (neg2 b136) b327 b383 b355 (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)

theorem d9457 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 240 ∨ v 7 ∨ ¬ v 235 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u7x0 (d9454 v h) b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : v 50 := u8x0 (d9455 v h) b240 b7 (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d9456 v h) (neg2 b50) (neg2 b199) (neg2 b235) (neg2 b158) b59 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b20 : v 20 := u3x2 h.g45.c6482 (neg2 b267) (neg2 b204)
  have b49 : ¬ v 49 := u4x0 (d9433 v h) b59 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b163 : ¬ v 163 := u7x3 (d9400 v h) (neg2 b199) (neg2 b158) (neg2 b235) b59 (neg2 b2) (neg2 b1)
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b153 : v 153 := u5x2 h.g38.c4908 b7 b36 b189 b225
  have b44 : v 44 := u5x2 h.g38.c4926 b7 b36 b189 b225
  have b355 : ¬ v 355 := u4x0 (d8776 v h) b58 b59 b265
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b3 : v 3 := u3x2 h.g45.c6439 (neg2 b262) (neg2 b153)
  have b43 : ¬ v 43 := u4x2 h.g5.c434 (neg2 b19) (neg2 b20) (neg2 b44)
  have b122 : ¬ v 122 := u10x0 (d7814 v h) b58 (neg2 b235) b356 b328 b384 b383 b355 b327 b231
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u5x5 h.g37.c4713 b6 b122 b43 (neg2 b199) (neg2 b235)

theorem d9458 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 93 ∨ ¬ v 57 ∨ v 58 ∨ v 73 ∨ v 340 ∨ v 339 ∨ v 338 ∨ v 59 ∨ v 105 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : ¬ v 74 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b63 : v 63 := u5x3 h.g21.c2906 b59 b73 b74 (neg2 b96)
  exact u4x4 h.g2.c174 (neg2 b1) (neg2 b13) (neg2 b57) (neg2 b63)

theorem d9459 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 73 ∨ v 340 ∨ v 312 ∨ v 311 ∨ v 339 ∨ ¬ v 17 ∨ v 298 ∨ ¬ v 50 ∨ v 163 ∨ ¬ v 199 ∨ v 310 ∨ v 338 ∨ ¬ v 158 ∨ v 59 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b57 : v 57 := u5x3 (d9170 v h) b59 b58 (neg2 b199) (neg2 b158)
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b74 : v 74 := u11x0 (d9458 v h) b93 (neg2 b57) b58 b73 b340 b339 b338 b59 b105 (neg2 b1)
  have b309 : v 309 := u5x1 h.g49.c6859 (neg2 b74) b310 b311 b312
  have b140 : v 140 := u2x1 h.g49.c6827 (neg2 b309)
  have b11 : v 11 := u2x1 (d8051 v h) (neg2 b140)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  exact u5x5 h.g42.c5620 b22 (neg2 b140) b163 b54 b62

end Cached8101.EightSquare
