import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup06

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9750 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 57 ∨ ¬ v 35 ∨ v 41 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b240 : v 240 := u5x0 (d9746 v h) b41 b7 (neg2 b2) (neg2 b1)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b204 : v 204 := u7x0 (d9749 v h) (neg2 b58) b57 (neg2 b35) b7 (neg2 b2) (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5020 b127 b163 (neg2 b204) (neg2 b240)
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  exact u5x5 (d8702 v h) b57 (neg2 b153) b356 b328 b384

theorem d9751 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 35 ∨ v 41 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b240 : v 240 := u5x0 (d9746 v h) b41 b7 (neg2 b2) (neg2 b1)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b43 : v 43 := u7x0 (d9101 v h) b376 b348 b320 b85 (neg2 b199) (neg2 b235)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b58 : ¬ v 58 := u7x0 (d9750 v h) b57 (neg2 b35) b41 b7 (neg2 b2) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b44 : v 44 := u4x1 (d9242 v h) b41 (neg2 b204) (neg2 b240)
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  exact u4x4 h.g8.c742 (neg2 b43) (neg2 b44) (neg2 b59) (neg2 b60)

theorem d9752 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 172 ∨ v 369 ∨ v 341 ∨ v 313 ∨ ¬ v 26 ∨ ¬ v 35 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b21 : v 21 := u9x0 (d9359 v h) b19 (neg2 b172) b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b29 : ¬ v 29 := u4x3 h.g4.c374 (neg2 b18) (neg2 b21) (neg2 b26)
  have b370 : ¬ v 370 := u3x0 h.g54.c7337 (neg2 b172) b29
  have b342 : ¬ v 342 := u3x0 h.g52.c7105 (neg2 b172) b29
  have b314 : ¬ v 314 := u3x0 h.g49.c6873 (neg2 b172) b29
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b28 : ¬ v 28 := u4x1 h.g6.c518 (neg2 b27) (neg2 b35) (neg2 b36)
  have b204 : v 204 := u13x2 (d9365 v h) (neg2 b26) (neg2 b36) (neg2 b27) (neg2 b240) b132 (neg2 b172) (neg2 b18) (neg2 b235) (neg2 b267) b168 (neg2 b2) (neg2 b1)
  exact u10x10 (d9095 v h) b28 (neg2 b204) b369 b341 b313 b370 b314 b342 (neg2 b240) b7

theorem d9753 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 41 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b240 : v 240 := u5x0 (d9746 v h) b41 b7 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b57 : v 57 := u6x0 (d9751 v h) (neg2 b35) b41 b7 (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b136 : ¬ v 136 := u7x0 (d9705 v h) (neg2 b26) (neg2 b57) (neg2 b49) b168 (neg2 b2) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b36 : ¬ v 36 := u11x0 (d9752 v h) (neg2 b172) b369 b341 b313 (neg2 b26) (neg2 b35) (neg2 b240) b7 (neg2 b2) (neg2 b1)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9754 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b291 : ¬ v 291 := u3x0 h.g47.c6680 (neg2 b235) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7144 (neg2 b235) b35
  have b375 : ¬ v 375 := u3x0 h.g55.c7376 (neg2 b235) b35
  have b319 : ¬ v 319 := u3x0 h.g50.c6912 (neg2 b235) b35
  have b153 : v 153 := u5x2 h.g36.c4668 b5 b35 (neg2 b199) (neg2 b235)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  exact u14x14 (d8611 v h) (neg2 b2) (neg2 b1) (neg2 b153) b375 b347 b319 b291 (neg2 b158) b374 b346 b318 b290 b35 b105

theorem d9755 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 57 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u4x0 (d9754 v h) b7 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x1 (d9753 v h) (neg2 b35) b7 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u7x0 (d9707 v h) (neg2 b41) (neg2 b49) b168 b132 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b204 : v 204 := u7x0 (d9749 v h) (neg2 b58) b57 (neg2 b35) b7 (neg2 b2) (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5020 b127 b163 (neg2 b204) (neg2 b240)
  have b60 : ¬ v 60 := u4x3 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58)
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b172 : ¬ v 172 := u15x4 (d9364 v h) (neg2 b20) (neg2 b27) (neg2 b240) b7 (neg2 b18) (neg2 b235) b356 b328 b384 (neg2 b267) b168 b50 (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  exact u5x5 h.g40.c5268 b21 b127 b163 b53 b61

theorem d9756 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u4x0 (d9754 v h) b7 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x1 (d9753 v h) (neg2 b35) b7 (neg2 b2) (neg2 b1)
  have b240 : v 240 := u7x0 (d9707 v h) (neg2 b41) (neg2 b49) b168 b132 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b58 : ¬ v 58 := u5x0 (d9755 v h) b57 b7 (neg2 b2) (neg2 b1)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b204 : v 204 := u5x3 h.g34.c4286 b25 b132 b168 b57
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b153 : v 153 := u5x2 h.g38.c4909 b7 b36 b189 (neg2 b240)
  have b310 : ¬ v 310 := u3x0 h.g49.c6836 (neg2 b153) b17
  have b366 : ¬ v 366 := u3x0 h.g54.c7300 (neg2 b153) b17
  have b338 : ¬ v 338 := u3x0 h.g51.c7068 (neg2 b153) b17
  exact u10x10 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b19 b365 b337 b309 b5

theorem d9757 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b18 : v 18 := u4x0 (d9682 v h) b7 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b235 : v 235 := u4x0 (d9708 v h) b7 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b168 : ¬ v 168 := u4x0 (d9732 v h) b7 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b262 : v 262 := u5x0 (d9667 v h) b270 b276 b7 b5
  have b199 : v 199 := u4x0 (d9737 v h) b7 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b27 : v 27 := u5x0 h.g37.c4776 b132 b168 (neg2 b199) (neg2 b235)
  have b49 : v 49 := u4x0 (d9745 v h) b7 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b163 : ¬ v 163 := u10x0 (d9747 v h) b50 (neg2 b27) (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b35 : v 35 := u4x0 (d9754 v h) b7 (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x1 (d9753 v h) (neg2 b35) b7 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b240 : v 240 := u7x0 (d9707 v h) (neg2 b41) (neg2 b49) b168 b132 (neg2 b2) (neg2 b1)
  have b57 : v 57 := u4x0 (d9756 v h) b7 (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g8.c730 (neg2 b41) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b25 : ¬ v 25 := u4x0 h.g7.c590 (neg2 b27) (neg2 b57) (neg2 b59)
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  have b294 : ¬ v 294 := u3x0 h.g47.c6705 (neg2 b235) b43
  have b122 : ¬ v 122 := u8x0 (d9260 v h) b294 b378 b322 b350 (neg2 b199) b43 b42
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b26 : v 26 := u5x0 h.g35.c4536 b132 b168 b50 b58
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b3 : ¬ v 3 := u4x0 h.g4.c338 (neg2 b6) (neg2 b57) (neg2 b59)
  have b136 : ¬ v 136 := u7x0 (d9705 v h) (neg2 b26) (neg2 b57) (neg2 b49) b168 (neg2 b2) (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : ¬ v 172 := u11x1 (d9752 v h) (neg2 b36) b369 b341 b313 (neg2 b26) (neg2 b35) (neg2 b240) b7 (neg2 b2) (neg2 b1)
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d9758 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 168 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b52 : v 52 := u5x3 h.g39.c5031 b20 b127 (neg2 b168) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  exact u2x2 h.g45.c6438 (neg2 b262) b158

theorem d9759 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 52 ∨ ¬ v 18 ∨ ¬ v 41 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5284 b21 b127 b45 b53 b235

theorem d9760 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 49 ∨ ¬ v 168 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u5x0 (d9758 v h) (neg2 b168) b235 (neg2 b2) (neg2 b1)
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : v 18 := u5x0 h.g35.c4471 b127 b42 b50 b235
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u7x1 (d9514 v h) (neg2 b18) (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9499 v h) (neg2 b7) (neg2 b41) (neg2 b18) b235 (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b35 : v 35 := u5x1 h.g36.c4679 b5 (neg2 b163) b51 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b9 : ¬ v 9 := u7x0 (d9759 v h) (neg2 b52) (neg2 b18) (neg2 b41) b235 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b53 : v 53 := u9x0 (d9552 v h) b51 b325 (neg2 b244) (neg2 b163) b379 b351 b323 b89
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b54 : ¬ v 54 := u4x3 h.g7.c667 (neg2 b37) (neg2 b38) (neg2 b53)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d9761 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 27 ∨ v 158 ∨ ¬ v 35 ∨ v 240 ∨ v 52 ∨ v 42 ∨ ¬ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b204 : v 204 := u5x3 h.g36.c4546 b26 b132 b42 b240
  have b60 : v 60 := u6x0 (d9649 v h) (neg2 b204) (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g8.c686 (neg2 b35) (neg2 b59) (neg2 b60)
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  have b230 : v 230 := u5x4 h.g39.c4995 b8 b36 b158 b52
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6654 (neg2 b230) b26
  have b316 : ¬ v 316 := u3x0 h.g49.c6886 (neg2 b230) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7118 (neg2 b230) b26
  have b372 : ¬ v 372 := u3x0 h.g54.c7350 (neg2 b230) b26
  exact u12x12 (d9137 v h) b28 b344 b316 b288 b372 b286 b342 b314 b370 (neg2 b204) (neg2 b122) b26

theorem d9763 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 51 ∨ v 8 ∨ v 158 ∨ v 194 ∨ ¬ v 199 ∨ ¬ v 20 ∨ v 18 ∨ v 52 ∨ ¬ v 163 ∨ v 17 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b60 : v 60 := u5x4 h.g39.c4991 b8 b36 b158 b194
  have b230 : v 230 := u5x4 h.g39.c4995 b8 b36 b158 b52
  have b19 : ¬ v 19 := u4x0 h.g5.c490 (neg2 b20) (neg2 b59) (neg2 b60)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u15x15 (d9130 v h) (neg2 b230) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51

theorem d9764 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 35 ∨ v 194 ∨ ¬ v 199 ∨ ¬ v 20 ∨ v 240 ∨ v 18 ∨ ¬ v 50 ∨ ¬ v 163 ∨ ¬ v 41 ∨ v 379 ∨ v 351 ∨ v 323 ∨ v 89 ∨ v 17 ∨ ¬ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b306 : ¬ v 306 := u3x0 h.g48.c6806 (neg2 b168) b8
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b26 : v 26 := u10x0 (d9761 v h) (neg2 b27) b158 (neg2 b35) b240 b52 b42 (neg2 b168) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b36 : v 36 := u12x0 (d9763 v h) b51 b8 b158 b194 (neg2 b199) (neg2 b20) b18 b52 (neg2 b163) b17 (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b204 : ¬ v 204 := u6x1 (d9649 v h) b60 (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  exact u20x20 (d9598 v h) b204 b19 b25 b240 b306 b305 (neg2 b276) (neg2 b3) b309 b379 b351 b323 b89 (neg2 b50) (neg2 b41) (neg2 b163) (neg2 b199) b132 (neg2 b2) (neg2 b1)

theorem d9765 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 168 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : ¬ v 17 := u5x0 (d9758 v h) (neg2 b168) b235 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b41 : v 41 := u5x2 h.g33.c4227 b17 b127 b49 b235
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b50 : v 50 := u6x0 (d9760 v h) b49 (neg2 b168) b235 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b18 : ¬ v 18 := u7x0 (d9514 v h) b52 (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u4x2 (d9115 v h) b52 (neg2 b168) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b20 : v 20 := u5x0 h.g39.c5031 b127 (neg2 b168) b52 b235
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b194 : ¬ v 194 := u5x3 h.g35.c4468 b18 b127 b42 b235
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b158 : v 158 := u18x0 (d9764 v h) (neg2 b35) b194 (neg2 b199) (neg2 b20) b240 b18 (neg2 b50) (neg2 b163) (neg2 b41) b379 b351 b323 b89 b17 (neg2 b168) (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : v 19 := u13x10 (d9515 v h) (neg2 b8) (neg2 b6) (neg2 b35) b42 b225 b189 (neg2 b163) b153 b18 (neg2 b7) b5 (neg2 b1)
  exact u4x4 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b19) (neg2 b20)

theorem d9766 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : ¬ v 17 := u5x0 (d9758 v h) (neg2 b168) b235 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b49 : v 49 := u5x0 (d9765 v h) (neg2 b168) b235 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b296 : ¬ v 296 := u3x0 h.g48.c6723 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b20 : v 20 := u5x0 h.g39.c5031 b127 (neg2 b168) b52 b235
  have b18 : ¬ v 18 := u4x2 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b20)
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b163 : v 163 := u5x2 h.g35.c4453 b18 b127 b50 b235
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b323 : ¬ v 323 := u3x0 h.g50.c6945 (neg2 b122) b50
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b240 : ¬ v 240 := u8x6 (d9623 v h) (neg2 b122) b352 b296 b324 b380 b52 b50
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b278 : ¬ v 278 := u3x0 h.g46.c6574 (neg2 b168) b8
  have b36 : v 36 := u5x1 h.g39.c5013 b8 b44 b52 b230
  have b27 : v 27 := u5x0 h.g37.c4784 b132 (neg2 b163) (neg2 b199) b240
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b60 : ¬ v 60 := u4x3 h.g8.c686 (neg2 b35) (neg2 b36) (neg2 b59)
  have b204 : ¬ v 204 := u6x1 (d9649 v h) b60 (neg2 b122) (neg2 b168) (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x1 (d8038 v h) b204 b41 b240
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u8x0 (d9346 v h) (neg2 b25) b132 (neg2 b42) b240 (neg2 b49) (neg2 b2) (neg2 b1)
  have b279 : ¬ v 279 := u3x0 h.g46.c6581 (neg2 b199) b6
  have b256 : ¬ v 256 := u3x1 h.g46.c6560 (neg2 b276) b15
  have b102 : v 102 := u11x0 (d9591 v h) b279 b311 b310 b278 b277 (neg2 b276) b309 (neg2 b3) b105 (neg2 b1)
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  exact u2x2 h.g29.c3747 (neg2 b198) b92

theorem d9767 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  exact u3x3 h.g45.c6433 (neg2 b261) (neg2 b132) b8

theorem d9768 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 262 ∨ ¬ v 199 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 41 ∨ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b27 : v 27 := u3x2 h.g45.c6515 (neg2 b271) (neg2 b199)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b6 : ¬ v 6 := u9x1 (d9606 v h) b240 b49 b168 b41 (neg2 b163) (neg2 b199) b132 (neg2 b59)
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  exact u17x17 (d9592 v h) (neg2 b25) (neg2 b27) b278 b362 b306 b361 b305 b277 (neg2 b276) b309 (neg2 b3) (neg2 b163) (neg2 b199) (neg2 b17) b18 b105 (neg2 b1)

theorem d9769 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 240 ∨ v 52 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b324 : ¬ v 324 := u3x0 h.g50.c6952 (neg2 b153) b49
  have b296 : ¬ v 296 := u3x0 h.g48.c6720 (neg2 b153) b49
  have b380 : ¬ v 380 := u3x0 h.g55.c7416 (neg2 b153) b49
  have b352 : ¬ v 352 := u3x0 h.g53.c7184 (neg2 b153) b49
  exact u10x10 (d8977 v h) (neg2 b240) b296 b352 b380 b324 b379 b351 b323 b52 b295

theorem d9770 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 308 ∨ v 312 ∨ ¬ v 27 ∨ v 305 ∨ v 309 ∨ ¬ v 3 ∨ ¬ v 199 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  exact u10x10 (d9141 v h) (neg2 b199) b310 b19 b105 b309 b312 b308 b306 b305 b6

theorem d9771 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ ¬ v 199 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 41 ∨ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b27 : v 27 := u3x2 h.g45.c6515 (neg2 b271) (neg2 b199)
  have b240 : v 240 := u10x0 (d9768 v h) b262 (neg2 b199) (neg2 b163) (neg2 b17) b41 b49 b168 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b25 : ¬ v 25 := u11x0 (d9770 v h) b308 b312 (neg2 b27) b305 b309 (neg2 b3) (neg2 b199) (neg2 b163) (neg2 b17) b105
  have b57 : v 57 := u4x3 (d8028 v h) b25 b168 b49
  have b19 : ¬ v 19 := u4x1 h.g5.c478 (neg2 b17) (neg2 b57) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g4.c338 (neg2 b3) (neg2 b57) (neg2 b59)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  exact u10x10 (d9141 v h) (neg2 b199) b310 b19 b105 b309 b312 b308 b306 b305 b6

theorem d9772 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 6 ∨ v 41 ∨ v 49 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b25) (neg2 b27)
  exact u4x4 (d7992 v h) b3 b57 b41 b49

theorem d9773 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 244 ∨ v 311 ∨ v 367 ∨ v 339 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 310 ∨ v 338 ∨ v 366 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7088 (neg2 b244) b21
  have b312 : ¬ v 312 := u3x0 h.g49.c6856 (neg2 b244) b21
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9774 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 244 ∨ v 89 ∨ v 51 ∨ ¬ v 163 ∨ v 379 ∨ v 351 ∨ v 323 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b325 : v 325 := u9x2 (d9552 v h) b53 b51 (neg2 b244) (neg2 b163) b379 b351 b323 b89
  exact u3x3 h.g50.c6964 (neg2 b325) (neg2 b244) b53

theorem d9775 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 311 ∨ v 367 ∨ v 339 ∨ v 51 ∨ ¬ v 34 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 240 ∨ v 204 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 50 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 49 ∨ v 168 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b37 : v 37 := u5x1 h.g41.c5395 b29 b168 b204 b240
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  exact u8x8 (d9774 v h) b53 (neg2 b244) b89 b51 (neg2 b163) b379 b351 b323

theorem d9776 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 269 ∨ ¬ v 25 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b269 : v 269 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b29 : v 29 := u3x2 h.g45.c6500 (neg2 b269) (neg2 b136)
  exact u4x4 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25) (neg2 b29)

theorem d9777 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 51 ∨ ¬ v 244 ∨ ¬ v 34 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 240 ∨ v 204 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 199 ∨ ¬ v 50 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 49 ∨ v 168 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u20x20 (d9775 v h) (neg2 b244) b311 b367 b339 b51 (neg2 b34) b365 b309 b337 b240 b204 b310 b338 b366 (neg2 b50) (neg2 b163) (neg2 b17) b49 b168 b5

theorem d9778 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 262 ∨ ¬ v 163 ∨ v 18 ∨ ¬ v 17 ∨ v 41 ∨ v 235 ∨ ¬ v 59 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  exact u9x9 (d8382 v h) (neg2 b262) b41 b18 b57 (neg2 b17) b235 (neg2 b163) b127 (neg2 b19)

theorem d9779 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 19 ∨ ¬ v 199 ∨ ¬ v 50 ∨ ¬ v 163 ∨ ¬ v 17 ∨ v 41 ∨ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b262 : v 262 := u9x0 (d9771 v h) (neg2 b199) (neg2 b163) (neg2 b17) b41 b49 b168 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b34 : v 34 := u5x1 h.g36.c4591 b26 (neg2 b158) b204 b240
  have b27 : ¬ v 27 := u6x0 (d9772 v h) (neg2 b25) (neg2 b6) b41 b49 (neg2 b59)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b35 : v 35 := u5x1 h.g38.c4838 b27 (neg2 b163) (neg2 b199) b240
  have b51 : v 51 := u19x1 (d9777 v h) b19 (neg2 b244) (neg2 b34) b365 b309 b337 b240 b204 b310 b338 b366 (neg2 b199) (neg2 b50) (neg2 b163) (neg2 b17) b49 b168 b5
  exact u4x4 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d9780 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 51 ∨ ¬ v 240 ∨ ¬ v 199 ∨ ¬ v 50 ∨ ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b28 : ¬ v 28 := u4x3 h.g0.c65 (neg2 b2) (neg2 b7) (neg2 b26)
  have b27 : ¬ v 27 := u4x1 h.g6.c568 (neg2 b26) (neg2 b50) (neg2 b51)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9781 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u4x0 (d8017 v h) b235 b41 b49
  have b18 : ¬ v 18 := u4x3 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b163 : v 163 := u6x0 (d9597 v h) b235 (neg2 b17) b18 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u5x0 (d9767 v h) (neg2 b17) b235 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b262 : v 262 := u9x0 (d9771 v h) (neg2 b199) (neg2 b163) (neg2 b17) b41 b49 b168 (neg2 b2) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b19 : ¬ v 19 := u9x0 (d9778 v h) (neg2 b262) (neg2 b163) b18 (neg2 b17) b41 b235 (neg2 b59) b127
  have b240 : v 240 := u11x0 (d9779 v h) b19 (neg2 b199) (neg2 b50) (neg2 b163) (neg2 b17) b41 b49 b168 (neg2 b2) (neg2 b1)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b26 : ¬ v 26 := u8x0 (d9780 v h) (neg2 b51) (neg2 b240) (neg2 b199) (neg2 b50) (neg2 b163) (neg2 b2) (neg2 b1)
  have b34 : v 34 := u5x1 h.g36.c4584 b26 b168 b204 b58
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b35 : ¬ v 35 := u4x1 h.g7.c652 (neg2 b34) (neg2 b50) (neg2 b51)
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d9782 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ ¬ v 50 ∨ ¬ v 25 ∨ v 240 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b13 : ¬ v 13 := u8x0 (d9460 v h) (neg2 b25) b168 (neg2 b50) b240 b132 (neg2 b2) (neg2 b1)
  have b15 : ¬ v 15 := u8x0 (d9653 v h) (neg2 b25) b240 (neg2 b50) b168 b132 (neg2 b2) (neg2 b1)
  have b11 : v 11 := u4x0 (d7897 v h) b13 b5 b15
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d9783 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 132 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : v 8 := u3x2 h.g45.c6433 (neg2 b261) (neg2 b132)
  exact u4x4 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3) (neg2 b8)

theorem d9784 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 35 ∨ v 189 ∨ v 153 ∨ v 275 ∨ ¬ v 163 ∨ ¬ v 50 ∨ ¬ v 25 ∨ v 240 ∨ v 42 ∨ v 49 ∨ v 270 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b34 : v 34 := u5x1 h.g36.c4600 b26 b42 b204 b240
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b53 : v 53 := u8x0 (d9774 v h) (neg2 b244) b89 b51 (neg2 b163) b379 b351 b323
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9785 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 35 ∨ ¬ v 132 ∨ v 153 ∨ v 17 ∨ v 52 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 18 ∨ ¬ v 41 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b8 : ¬ v 8 := u13x0 (d9515 v h) (neg2 b6) (neg2 b35) b42 b225 b189 (neg2 b163) b153 b18 (neg2 b7) b19 b5 (neg2 b1)
  have b230 : v 230 := u5x4 h.g38.c4986 b8 (neg2 b132) b44 b52
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b312 : ¬ v 312 := u3x0 h.g49.c6853 (neg2 b230) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  exact u4x4 (d7871 v h) b75 b76 b5 b74

theorem d9786 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 132 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 50 ∨ v 18 ∨ ¬ v 25 ∨ v 240 ∨ ¬ v 41 ∨ v 49 ∨ v 270 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b204 : v 204 := u14x0 (d9784 v h) (neg2 b35) b189 b153 b275 (neg2 b163) (neg2 b50) (neg2 b25) b240 b42 b49 b270 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u12x0 (d9785 v h) (neg2 b35) (neg2 b132) b153 b17 b52 (neg2 b163) (neg2 b199) b18 (neg2 b41) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b8 : ¬ v 8 := u4x1 h.g2.c210 (neg2 b6) (neg2 b19) (neg2 b20)
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  exact u5x5 h.g39.c5012 b8 b36 b44 (neg2 b204) b60

theorem d9787 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 240 ∨ v 49 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9781 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b20 : v 20 := u5x0 h.g39.c5040 b127 b44 b52 b235
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b132 : v 132 := u7x0 (d9782 v h) (neg2 b50) (neg2 b25) b240 b168 (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b35 : ¬ v 35 := u15x0 (d9786 v h) (neg2 b132) b153 (neg2 b20) (neg2 b163) (neg2 b199) (neg2 b50) b18 (neg2 b25) b240 (neg2 b41) b49 b270 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9788 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 49 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9781 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b18 : v 18 := u6x0 (d9787 v h) b240 b49 b235 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u7x1 (d9514 v h) (neg2 b18) (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9499 v h) (neg2 b7) (neg2 b41) (neg2 b18) b235 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b9 : ¬ v 9 := u7x0 (d9759 v h) (neg2 b52) (neg2 b18) (neg2 b41) b235 (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b34 : v 34 := u5x1 h.g36.c4600 b26 b42 b204 b240
  have b19 : ¬ v 19 := u9x6 (d9522 v h) b240 b42 (neg2 b163) (neg2 b199) (neg2 b18) b50 (neg2 b2) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b21 : v 21 := u12x0 (d9773 v h) (neg2 b244) b311 b367 b339 b365 b309 b337 b310 b338 b366 b5
  have b43 : v 43 := u9x1 (d9683 v h) b248 b19 b50 b320 (neg2 b163) (neg2 b199) b309 b5
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : v 189 := u7x4 (d9480 v h) (neg2 b21) (neg2 b34) b153 (neg2 b18) b225 (neg2 b2)
  have b57 : ¬ v 57 := u4x2 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b59)
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9789 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 51 ∨ v 153 ∨ ¬ v 20 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 50 ∨ v 18 ∨ ¬ v 240 ∨ v 44 ∨ v 42 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b26 : ¬ v 26 := u8x0 (d9780 v h) (neg2 b51) (neg2 b240) (neg2 b199) (neg2 b50) (neg2 b163) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  have b204 : v 204 := u5x3 h.g36.c4602 b26 b34 b42 b58
  have b293 : ¬ v 293 := u3x0 h.g47.c6698 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b122 : ¬ v 122 := u8x0 (d9066 v h) b44 b293 b377 b349 b321 b42 (neg2 b240)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b8 : v 8 := u5x0 h.g38.c4960 b122 b44 b52 (neg2 b240)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b225 : ¬ v 225 := u9x0 (d9310 v h) b311 b367 b339 b310 b366 b338 b17 b5
  exact u13x13 (d9515 v h) (neg2 b8) (neg2 b6) (neg2 b35) b42 b225 b189 (neg2 b163) b153 b18 (neg2 b7) b19 b5 (neg2 b1)

theorem d9790 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 49 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b240 : v 240 := u5x0 (d9788 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b41 : v 41 := u5x0 (d9781 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b50 : v 50 := u5x3 h.g35.c4471 b18 b127 b42 b235
  have b199 : v 199 := u5x3 h.g35.c4465 b18 b127 b42 b235
  have b163 : v 163 := u6x0 (d9527 v h) (neg2 b50) b235 b49 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b20 : v 20 := u5x0 h.g39.c5040 b127 b44 b52 b235
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b325 : ¬ v 325 := u3x0 h.g50.c6963 (neg2 b240) b52
  have b153 : ¬ v 153 := u4x0 (d9769 v h) (neg2 b240) b52 b49
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b35 : ¬ v 35 := u13x0 (d9789 v h) (neg2 b51) b153 (neg2 b20) (neg2 b163) (neg2 b199) (neg2 b50) b18 (neg2 b240) b44 b42 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 (d8469 v h) (neg2 b163) b35 b5
  have b225 : v 225 := u5x4 h.g36.c4676 b5 b35 (neg2 b163) (neg2 b199)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d9791 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 271 ∨ v 270 ∨ ¬ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b132 : ¬ v 132 := u4x1 (d9783 v h) (neg2 b261) (neg2 b7) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9792 (v : Nat → Prop) (h : Inputs v) : v 132 ∨ ¬ v 35 ∨ v 225 ∨ ¬ v 244 ∨ v 9 ∨ v 204 ∨ v 153 ∨ v 11 ∨ v 17 ∨ v 168 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : ¬ v 132 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b29 : v 29 := u5x0 h.g41.c5342 b132 b168 b204 (neg2 b244)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b30 : ¬ v 30 := u4x1 h.g6.c527 (neg2 b29) (neg2 b37) (neg2 b38)
  have b62 : ¬ v 62 := u4x3 h.g8.c688 (neg2 b35) (neg2 b38) (neg2 b59)
  exact u5x5 h.g42.c5668 b30 b132 b168 b204 b62

theorem d9793 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 158 ∨ v 316 ∨ v 292 ∨ v 285 ∨ v 313 ∨ ¬ v 199 ∨ v 20 ∨ ¬ v 240 ∨ ¬ v 41 ∨ v 49 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b316 : ¬ v 316 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b43 : v 43 := u6x4 (d9014 v h) (neg2 b132) b20 (neg2 b240) b44 b292
  have b57 : ¬ v 57 := u4x2 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b59)
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b27 : ¬ v 27 := u4x1 h.g6.c534 (neg2 b25) (neg2 b41) (neg2 b43)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9794 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : v 41 := u5x0 (d9781 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b240 : v 240 := u5x0 (d9788 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u5x0 (d9790 v h) b49 b235 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b199 : v 199 := u5x2 (d9336 v h) b235 (neg2 b18) (neg2 b2) (neg2 b1)
  have b52 : v 52 := u7x1 (d9514 v h) (neg2 b18) (neg2 b7) b235 b49 (neg2 b2) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9499 v h) (neg2 b7) (neg2 b41) (neg2 b18) b235 (neg2 b2) (neg2 b1)
  have b153 : ¬ v 153 := u4x0 (d8008 v h) b17 b235 b49
  have b163 : v 163 := u4x3 (d7999 v h) b49 b235 b17
  have b204 : ¬ v 204 := u5x3 h.g39.c5037 b20 b127 b44 b235
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b9 : ¬ v 9 := u7x0 (d9759 v h) (neg2 b52) (neg2 b18) (neg2 b41) b235 (neg2 b2) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b316 : ¬ v 316 := u2x0 h.g49.c6884 b248
  have b262 : v 262 := u5x0 (d9791 v h) b271 b270 (neg2 b7) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b132 : ¬ v 132 := u14x0 (d9793 v h) (neg2 b158) b316 b292 b285 b313 (neg2 b199) b20 (neg2 b240) (neg2 b41) b49 b168 (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  exact u11x11 (d9792 v h) b132 (neg2 b35) b225 (neg2 b244) b9 b204 b153 b11 b17 b168 (neg2 b59)

theorem d9795 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x0 (d9794 v h) b235 (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b17 : ¬ v 17 := u5x1 (d9767 v h) b50 b235 (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u4x0 (d9766 v h) b235 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b41 : ¬ v 41 := u7x2 (d8425 v h) (neg2 b2) (neg2 b1) b18 (neg2 b49) b235 b127
  have b42 : v 42 := u5x2 h.g35.c4471 b18 b127 b50 b235
  have b158 : ¬ v 158 := u5x2 h.g35.c4462 b18 b127 b50 b235
  have b163 : v 163 := u5x2 h.g35.c4453 b18 b127 b50 b235
  have b189 : ¬ v 189 := u4x3 (d8014 v h) b17 b235 b41
  have b199 : v 199 := u4x2 (d8011 v h) b17 b235 b41
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b271 : v 271 := u5x1 (d9791 v h) b262 b270 (neg2 b7) (neg2 b1)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b132 : ¬ v 132 := u4x1 (d9783 v h) (neg2 b261) (neg2 b7) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b27 : v 27 := u3x2 h.g45.c6515 (neg2 b271) (neg2 b199)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b240 : ¬ v 240 := u4x3 (d9242 v h) b41 b44 (neg2 b204)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b26 : v 26 := u5x0 h.g36.c4561 (neg2 b122) b168 b50 b240
  have b13 : ¬ v 13 := u8x0 (d9375 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9372 v h) (neg2 b26) b132 b240 b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b225 : ¬ v 225 := u4x2 (d8512 v h) b41 b43 (neg2 b199)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b61 : ¬ v 61 := u4x3 h.g8.c687 (neg2 b35) (neg2 b37) (neg2 b59)
  have b29 : ¬ v 29 := u4x1 h.g6.c519 (neg2 b27) (neg2 b35) (neg2 b37)
  have b31 : ¬ v 31 := u4x1 h.g6.c521 (neg2 b27) (neg2 b35) (neg2 b39)
  have b53 : v 53 := u5x3 h.g41.c5349 b29 b132 b168 b61
  have b55 : v 55 := u5x3 h.g43.c5997 b31 b132 b168 b240
  exact u4x4 h.g7.c668 (neg2 b37) (neg2 b39) (neg2 b53) (neg2 b55)

theorem d9796 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u4x0 (d9794 v h) b235 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b18 : v 18 := u4x0 (d9795 v h) b235 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g1.c146 (neg2 b1) (neg2 b13) (neg2 b49)
  have b47 : ¬ v 47 := u4x3 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b44)
  exact u5x5 h.g43.c5934 b23 b127 b47 b55 b235

theorem d9797 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : v 49 := u4x0 (d9794 v h) b235 (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b18 : v 18 := u4x0 (d9795 v h) b235 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b11 : ¬ v 11 := u7x0 (d9422 v h) (neg2 b7) (neg2 b18) b235 (neg2 b49) (neg2 b2) (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5040 b20 b127 b52 b235
  have b13 : ¬ v 13 := u4x0 (d9796 v h) b235 (neg2 b2) (neg2 b1)
  have b15 : v 15 := u4x3 (d7897 v h) b11 b13 b5
  have b56 : ¬ v 56 := u4x3 h.g1.c147 (neg2 b1) (neg2 b15) (neg2 b49)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b48 : ¬ v 48 := u4x3 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44)
  exact u5x5 h.g44.c6259 b24 b127 b48 b56 b235

theorem d9798 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 41 ∨ v 240 ∨ ¬ v 168 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b132 : v 132 := u5x1 h.g35.c4537 b26 (neg2 b158) b204 b240
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b57 : v 57 := u4x1 (d7992 v h) b3 b41 b49
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  exact u4x4 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b57) (neg2 b59)

theorem d9799 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 27 ∨ v 58 ∨ v 342 ∨ v 314 ∨ v 286 ∨ v 370 ∨ v 28 ∨ v 26 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : ¬ v 158 := u5x2 h.g35.c4458 b18 b127 b199 b58
  have b163 : v 163 := u5x2 h.g35.c4449 b18 b127 b199 b58
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b271 : v 271 := u5x1 (d9791 v h) b262 b270 (neg2 b7) (neg2 b1)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u12x12 (d9137 v h) b28 b344 b316 b288 b372 b286 b342 b314 b370 (neg2 b204) (neg2 b122) b26

theorem d9800 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 240 ∨ ¬ v 168 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b286 : ¬ v 286 := u3x0 h.g47.c6640 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b17 : ¬ v 17 := u7x0 (d9798 v h) b41 b240 (neg2 b168) b49 (neg2 b2) (neg2 b1)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b199 : v 199 := u12x0 (d9799 v h) b27 b58 b342 b314 b286 b370 b28 b26 b18 (neg2 b2) (neg2 b1)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b122 : ¬ v 122 := u14x0 (d9091 v h) b316 b288 b372 b344 b287 b371 b343 b315 b370 b314 b286 b342 b26
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b230 : v 230 := u4x0 (d7990 v h) b3 b49 b41
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b20 : v 20 := u5x0 h.g39.c5033 b127 (neg2 b168) b52 b60
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  exact u3x3 h.g48.c6813 (neg2 b307) (neg2 b199) b6

theorem d9801 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 306 ∨ v 3 ∨ ¬ v 199 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9802 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 168 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b262 : v 262 := u2x1 (d7541 v h) (neg2 b267)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b6 : v 6 := u5x0 (d9801 v h) b306 b3 (neg2 b199) (neg2 b235)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b52 : v 52 := u5x3 h.g39.c5033 b20 b127 (neg2 b168) b60
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  exact u7x7 (d9030 v h) b51 b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)

theorem d9803 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 240 ∨ ¬ v 168 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u7x0 (d9800 v h) b240 (neg2 b168) b18 b49 (neg2 b2) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b3 : v 3 := u4x1 (d7974 v h) b158 b49 b57
  have b204 : ¬ v 204 := u4x2 (d9126 v h) b60 b57 (neg2 b168)
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b270 : v 270 := u5x2 (d9791 v h) b262 b271 (neg2 b7) (neg2 b1)
  have b132 : ¬ v 132 := u3x1 h.g45.c6433 (neg2 b261) b8
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b26 : v 26 := u5x0 h.g36.c4546 b132 b42 b204 b240
  exact u4x4 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58) (neg2 b59)

theorem d9804 (v : Nat → Prop) (h : Inputs v) : v 262 ∨ v 275 ∨ v 276 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b262 : ¬ v 262 := fun z => rejected (Or.inl z)
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  have b273 : ¬ v 273 := u2x0 (d7648 v h) (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u3x3 h.g46.c6540 (neg2 b274) (neg2 b163) b5

theorem d9805 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 20 ∨ ¬ v 168 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  exact u5x5 (d9801 v h) b6 b306 b3 (neg2 b199) (neg2 b235)

theorem d9806 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b20 : v 20 := u5x0 (d9802 v h) (neg2 b168) b49 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b199 : ¬ v 199 := u6x0 (d9805 v h) (neg2 b20) (neg2 b168) b18 (neg2 b2) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b240 : v 240 := u7x1 (d9803 v h) b199 (neg2 b168) b18 b49 (neg2 b2) (neg2 b1)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b19 : ¬ v 19 := u4x0 h.g5.c462 (neg2 b20) (neg2 b51) (neg2 b52)
  have b60 : ¬ v 60 := u4x3 h.g9.c770 (neg2 b51) (neg2 b52) (neg2 b59)
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b36 : v 36 := u5x1 h.g39.c4991 b8 b158 b194 b60
  exact u4x4 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d9807 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 132 ∨ v 168 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b50 : ¬ v 50 := u7x1 (d9782 v h) b132 (neg2 b25) b240 b168 (neg2 b2) (neg2 b1)
  exact u5x5 h.g35.c4534 b26 b132 b168 b50 b240

theorem d9808 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 199 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b168 : ¬ v 168 := u5x0 (d9806 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u5x1 (d9791 v h) b262 b270 (neg2 b7) (neg2 b1)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b132 : ¬ v 132 := u4x1 (d9783 v h) (neg2 b261) (neg2 b7) (neg2 b1)
  have b240 : v 240 := u6x0 (d9807 v h) b132 b168 b49 (neg2 b2) (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c4993 b8 b158 (neg2 b204) (neg2 b240)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : v 275 := u4x1 (d9804 v h) b262 b276 b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b194 : ¬ v 194 := u12x0 (d9556 v h) b368 b340 b312 b310 b366 b338 b365 b309 b337 b18 b5
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b41 : v 41 := u12x0 (d9568 v h) b194 (neg2 b21) (neg2 b20) b17 (neg2 b208) (neg2 b7) b199 b158 b49 b127 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b320 : ¬ v 320 := u3x0 h.g50.c6920 (neg2 b122) b42
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  exact u7x7 (d9105 v h) b44 (neg2 b204) b320 b348 b376 b292 (neg2 b240)

theorem d9809 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u5x0 (d9806 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b271 : v 271 := u5x1 (d9791 v h) b262 b270 (neg2 b7) (neg2 b1)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b132 : ¬ v 132 := u4x1 (d9783 v h) (neg2 b261) (neg2 b7) (neg2 b1)
  have b269 : ¬ v 269 := u2x0 h.g56.c7521 (neg2 b271)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b240 : v 240 := u6x0 (d9807 v h) b132 b168 b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d9808 v h) b199 b18 b49 (neg2 b2) (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b50 : ¬ v 50 := u4x0 h.g9.c764 (neg2 b51) (neg2 b58) (neg2 b59)
  have b17 : v 17 := u4x2 (d8013 v h) b41 b57 b199
  exact u17x17 (d9567 v h) (neg2 b17) b365 b309 b337 (neg2 b235) b269 (neg2 b7) b50 b361 b333 b305 b277 (neg2 b266) b272 (neg2 b3) b5 (neg2 b1)

theorem d9810 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 132 ∨ v 194 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b60 : ¬ v 60 := u4x3 h.g5.c490 (neg2 b19) (neg2 b20) (neg2 b59)
  have b44 : ¬ v 44 := u7x0 (d9382 v h) (neg2 b19) (neg2 b7) (neg2 b20) (neg2 b235) (neg2 b199) (neg2 b1)
  have b8 : v 8 := u5x0 h.g38.c4982 (neg2 b132) b44 b194 b60
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 (d9801 v h) b6 b306 b3 (neg2 b199) (neg2 b235)

theorem d9811 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u5x0 (d9809 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b168 : ¬ v 168 := u5x0 (d9806 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b132 : v 132 := u6x1 (d9807 v h) b240 b168 b49 (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b313 : ¬ v 313 := u3x0 h.g49.c6864 (neg2 b132) b28
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b20 : ¬ v 20 := u9x0 (d9810 v h) (neg2 b132) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b337 : ¬ v 337 := u3x0 h.g51.c7063 (neg2 b132) b20
  have b309 : ¬ v 309 := u3x0 h.g49.c6831 (neg2 b132) b20
  have b365 : ¬ v 365 := u3x0 h.g54.c7295 (neg2 b132) b20
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b34 : v 34 := u5x1 h.g36.c4582 b26 b168 b204 b240
  have b19 : v 19 := u10x5 (d9309 v h) (neg2 b235) (neg2 b199) b310 b366 b338 b365 b337 b309 b5
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b59)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  have b60 : v 60 := u5x4 h.g39.c5051 b20 (neg2 b132) b163 b52
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b17 : v 17 := u4x3 (d8001 v h) b49 b57 b163
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9812 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 240 ∨ v 194 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b20)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b44 : ¬ v 44 := u7x0 (d9382 v h) (neg2 b19) (neg2 b7) (neg2 b20) (neg2 b235) (neg2 b199) (neg2 b1)
  have b8 : v 8 := u5x0 h.g39.c5008 b36 b44 b194 (neg2 b240)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g2.c210 (neg2 b8) (neg2 b19) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 (d9801 v h) b6 b306 b3 (neg2 b199) (neg2 b235)

theorem d9813 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 17 ∨ v 204 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 199 ∨ v 168 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b35 : v 35 := u5x1 h.g36.c4677 b5 (neg2 b163) (neg2 b199) (neg2 b235)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b19 : v 19 := u10x1 (d9462 v h) (neg2 b136) (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b35)
  have b57 : ¬ v 57 := u4x2 h.g5.c478 (neg2 b17) (neg2 b19) (neg2 b59)
  have b25 : v 25 := u5x0 h.g34.c4340 b33 b168 b204 b57
  have b269 : ¬ v 269 := u4x1 (d9776 v h) (neg2 b136) (neg2 b25) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  exact u3x3 h.g46.c6523 (neg2 b272) (neg2 b235) b27

theorem d9814 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 35 ∨ ¬ v 51 ∨ v 163 ∨ ¬ v 17 ∨ v 340 ∨ v 310 ∨ v 338 ∨ v 366 ∨ ¬ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b136 : ¬ v 136 := u10x0 (d9462 v h) b19 (neg2 b17) (neg2 b199) b310 b338 b366 (neg2 b235) b5 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b277 : ¬ v 277 := u2x0 h.g46.c6562 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b306 : ¬ v 306 := u4x0 (d9369 v h) (neg2 b274) (neg2 b262) (neg2 b2)
  have b10 : v 10 := u3x2 h.g45.c6442 (neg2 b262) (neg2 b172)
  have b6 : v 6 := u12x0 (d9634 v h) b306 b277 b339 b340 b338 (neg2 b158) (neg2 b199) (neg2 b235) (neg2 b17) (neg2 b2) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b51)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b21 : v 21 := u5x0 h.g40.c5268 b127 b163 b53 b61
  have b9 : v 9 := u5x0 h.g40.c5169 b37 (neg2 b172) b53 b61
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17) (neg2 b21)

theorem d9815 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u5x0 (d9809 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b240 : v 240 := u5x0 (d9811 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u9x0 (d9812 v h) (neg2 b240) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b168 : ¬ v 168 := u5x0 (d9806 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u10x0 (d9813 v h) (neg2 b17) b204 b310 b338 b366 (neg2 b199) b168 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b51 : v 51 := u7x0 (d9030 v h) b49 b50 (neg2 b235) b295 (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b25 : v 25 := u4x0 (d8028 v h) b168 b49 b57
  have b35 : v 35 := u7x0 (d9739 v h) b225 (neg2 b199) (neg2 b158) (neg2 b235) b5 (neg2 b2)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b288 : ¬ v 288 := u3x0 h.g47.c6656 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b19 : v 19 := u12x0 (d9814 v h) (neg2 b35) (neg2 b51) b163 (neg2 b17) b340 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b25)
  have b132 : v 132 := u5x1 h.g37.c4776 b27 b168 (neg2 b199) (neg2 b235)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b313 : ¬ v 313 := u3x0 h.g49.c6864 (neg2 b132) b28
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g16.c2005 b36 b77 b78 b79 b80

theorem d9816 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 163 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x0 (d9809 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9815 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b240 : v 240 := u5x0 (d9811 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b295 : ¬ v 295 := u2x0 (d8065 v h) b49
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b52 : v 52 := u8x2 (d9032 v h) (neg2 b158) (neg2 b240) b379 b351 b323 b50 b295
  have b57 : ¬ v 57 := u4x2 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b58)
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b8 : ¬ v 8 := u6x2 (d9713 v h) (neg2 b163) (neg2 b52) (neg2 b262) b49 (neg2 b235)
  have b36 : ¬ v 36 := u4x1 h.g7.c658 (neg2 b35) (neg2 b51) (neg2 b52)
  have b41 : v 41 := u5x2 h.g33.c4229 b17 b127 b49 b57
  have b44 : v 44 := u5x2 h.g39.c5009 b8 b36 b194 b60
  exact u4x4 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41) (neg2 b44)

theorem d9817 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u5x0 (d9809 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b17 : ¬ v 17 := u5x0 (d9815 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b240 : v 240 := u5x0 (d9811 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u9x0 (d9812 v h) (neg2 b240) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b168 : ¬ v 168 := u5x0 (d9806 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b50 : v 50 := u6x0 (d9816 v h) (neg2 b163) b18 b49 (neg2 b2) (neg2 b1)
  have b58 : ¬ v 58 := u4x2 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b59)
  have b26 : ¬ v 26 := u8x0 (d9780 v h) (neg2 b51) (neg2 b240) (neg2 b199) (neg2 b50) (neg2 b163) (neg2 b2) (neg2 b1)
  have b34 : ¬ v 34 := u4x0 h.g7.c652 (neg2 b35) (neg2 b50) (neg2 b51)
  exact u5x5 h.g36.c4584 b26 b34 b168 b204 b58

theorem d9818 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u5x0 (d9809 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b240 : v 240 := u5x0 (d9811 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u9x0 (d9812 v h) (neg2 b240) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u5x0 (d9815 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b163 : ¬ v 163 := u5x0 (d9817 v h) b18 b49 (neg2 b2) (neg2 b1)
  have b50 : v 50 := u10x1 (d9490 v h) b163 b17 (neg2 b19) (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  exact u4x4 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50) (neg2 b52)

theorem d9819 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 208 ∨ v 225 ∨ ¬ v 34 ∨ ¬ v 266 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 235 ∨ v 5 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  exact u7x7 (d9480 v h) (neg2 b21) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)

theorem d9820 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 225 ∨ ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 266 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 235 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u10x0 (d9819 v h) (neg2 b208) b225 (neg2 b34) (neg2 b266) b17 (neg2 b18) (neg2 b235) b5 (neg2 b2)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b34) (neg2 b35)

theorem d9821 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 266 ∨ v 240 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b132 : v 132 := u6x1 (d9807 v h) b240 b168 b49 (neg2 b2) (neg2 b1)
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b34 : v 34 := u8x2 (d9491 v h) b240 b168 b50 (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u10x0 (d9408 v h) (neg2 b18) (neg2 b158) (neg2 b7) b240 (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  exact u9x9 (d9820 v h) (neg2 b208) b225 (neg2 b2) (neg2 b34) (neg2 b266) b17 (neg2 b18) (neg2 b235) b5

theorem d9822 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 240 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b50 : v 50 := u6x0 (d9821 v h) (neg2 b266) b240 b49 (neg2 b2) (neg2 b1)
  have b19 : ¬ v 19 := u4x1 h.g5.c456 (neg2 b18) (neg2 b50) (neg2 b51)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b204 : ¬ v 204 := u9x1 (d9406 v h) b19 b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b34 : v 34 := u5x1 h.g36.c4582 b26 b168 b204 b240
  exact u4x4 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50) (neg2 b51)

theorem d9823 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b132 : v 132 := u6x1 (d9807 v h) b240 b168 b49 (neg2 b2) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g0.c59 (neg2 b1) (neg2 b7) (neg2 b25)
  have b285 : ¬ v 285 := u3x0 h.g47.c6632 (neg2 b132) b28
  have b313 : ¬ v 313 := u3x0 h.g49.c6864 (neg2 b132) b28
  have b261 : ¬ v 261 := u4x0 (d9783 v h) (neg2 b132) (neg2 b7) (neg2 b1)
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b369 : ¬ v 369 := u3x0 h.g54.c7328 (neg2 b132) b28
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b266 : ¬ v 266 := u5x0 (d9822 v h) b240 b49 (neg2 b2) (neg2 b1)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : v 274 := u4x3 (d8060 v h) b273 b275 b276
  have b163 : ¬ v 163 := u3x1 h.g46.c6540 (neg2 b274) b5
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b27 : ¬ v 27 := u4x1 h.g7.c590 (neg2 b25) (neg2 b57) (neg2 b59)
  have b372 : ¬ v 372 := u3x0 h.g54.c7351 (neg2 b235) b27
  have b288 : ¬ v 288 := u3x0 h.g47.c6655 (neg2 b235) b27
  have b316 : ¬ v 316 := u3x0 h.g49.c6887 (neg2 b235) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7119 (neg2 b235) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b77 : ¬ v 77 := u5x0 h.g47.c6660 b285 b286 b287 b288
  exact u4x4 h.g13.c1517 b77 b78 b79 b80

theorem d9824 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 58 ∨ ¬ v 51 ∨ ¬ v 163 ∨ ¬ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b50 : v 50 := u9x6 (d9415 v h) (neg2 b204) b58 (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) (neg2 b2) (neg2 b1)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  exact u4x4 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d9825 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b240 : v 240 := u4x0 (d9823 v h) b49 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b44 : v 44 := u5x2 h.g39.c5035 b20 b127 b199 (neg2 b240)
  have b163 : v 163 := u5x2 h.g39.c5017 b20 b127 b199 (neg2 b240)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b57 : v 57 := u5x4 h.g33.c4229 b17 b127 b41 b49
  have b225 : ¬ v 225 := u4x0 (d8018 v h) b17 b41 b49
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : ¬ v 204 := u7x0 (d9824 v h) b58 (neg2 b51) (neg2 b163) (neg2 b18) (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g36.c4584 b26 b168 b204 b58
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : ¬ v 208 := u9x0 (d9820 v h) b225 (neg2 b2) (neg2 b34) (neg2 b266) b17 (neg2 b18) (neg2 b235) b5
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d9826 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u4x0 (d9825 v h) b49 (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b35 : v 35 := u5x1 h.g36.c4677 b5 (neg2 b163) (neg2 b199) (neg2 b235)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b19 : v 19 := u6x1 (d9738 v h) (neg2 b163) (neg2 b199) (neg2 b235) b17 b5
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b50 : ¬ v 50 := u4x2 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b51)
  have b27 : ¬ v 27 := u10x2 (d9747 v h) (neg2 b163) b50 (neg2 b199) b168 (neg2 b235) b17 (neg2 b18) (neg2 b59) b5
  have b26 : v 26 := u6x4 (d8850 v h) b50 b58 b34 b20 b265
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  exact u8x8 (d9428 v h) (neg2 b26) b272 (neg2 b19) (neg2 b199) (neg2 b18) b270 (neg2 b2) (neg2 b1)

theorem d9827 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 34 ∨ v 26 ∨ v 339 ∨ v 189 ∨ v 225 ∨ v 340 ∨ v 20 ∨ v 17 ∨ ¬ v 18 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b153 : ¬ v 153 := u3x1 h.g51.c7068 (neg2 b338) b17
  have b21 : ¬ v 21 := u7x0 (d9480 v h) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)
  have b24 : v 24 := u5x4 h.g13.c1495 b20 b21 b78 (neg2 b75)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c405 (neg2 b18) (neg2 b24) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d9828 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b199 : v 199 := u4x0 (d9825 v h) b49 (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b163 : ¬ v 163 := u4x0 (d9826 v h) b49 (neg2 b2) (neg2 b1)
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b240 : v 240 := u4x0 (d9823 v h) b49 (neg2 b2) (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b19 : ¬ v 19 := u10x3 (d9490 v h) b163 b50 b17 (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b34 : v 34 := u5x1 h.g36.c4584 b26 b168 b204 b58
  have b107 : ¬ v 107 := u11x0 (d9827 v h) (neg2 b34) b26 b339 b189 b225 b340 b20 b17 (neg2 b18) (neg2 b2)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b153 : ¬ v 153 := u3x1 h.g49.c6836 (neg2 b310) b17
  have b21 : ¬ v 21 := u7x0 (d9480 v h) (neg2 b34) b153 (neg2 b18) b189 b225 (neg2 b2)
  have b172 : ¬ v 172 := u9x2 (d9359 v h) b21 b19 b365 b337 b309 (neg2 b235) (neg2 b199) b5
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b37 : ¬ v 37 := u4x3 h.g1.c94 (neg2 b2) (neg2 b9) (neg2 b34)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b53 : ¬ v 53 := u4x3 h.g1.c159 (neg2 b7) (neg2 b9) (neg2 b52)
  exact u5x5 h.g41.c5322 b21 b37 b163 b53 b61

theorem d9829 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 34 ∨ v 113 ∨ v 19 ∨ v 50 ∨ ¬ v 199 ∨ v 17 ∨ v 49 ∨ v 195 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b102 : v 102 := u2x1 (d7533 v h) (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  exact u3x3 h.g23.c3223 (neg2 b116) (neg2 b92) b49

theorem d9830 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b18 : v 18 := u4x0 (d9818 v h) b49 (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b168 : ¬ v 168 := u5x1 (d9802 v h) b20 b49 (neg2 b2) (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b240 : v 240 := u4x0 (d9823 v h) b49 (neg2 b2) (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b199 : v 199 := u4x0 (d9825 v h) b49 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b163 : ¬ v 163 := u4x0 (d9826 v h) b49 (neg2 b2) (neg2 b1)
  have b204 : ¬ v 204 := u5x3 h.g39.c5020 b20 b127 b163 (neg2 b240)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u5x4 h.g33.c4210 b17 b127 b163 b49
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b50 : ¬ v 50 := u4x2 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b52)
  have b35 : v 35 := u7x0 (d9739 v h) b225 (neg2 b199) (neg2 b158) (neg2 b235) b5 (neg2 b2)
  have b19 : ¬ v 19 := u10x3 (d9490 v h) b163 b50 b17 (neg2 b7) (neg2 b235) (neg2 b158) b49 (neg2 b2) (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g8.c674 (neg2 b35) (neg2 b57) (neg2 b59)
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b26 : v 26 := u4x0 (d9828 v h) b49 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b27 : v 27 := u3x2 h.g46.c6523 (neg2 b272) (neg2 b235)
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b107 : ¬ v 107 := u9x0 (d9829 v h) b34 b113 b19 b50 (neg2 b199) b17 b49 b195
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  have b110 : ¬ v 110 := u3x0 h.g22.c3171 (neg2 b74) b20
  have b310 : v 310 := u5x2 h.g49.c6859 (neg2 b74) b309 b311 b312
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b176 : v 176 := u2x1 h.g49.c6835 (neg2 b310)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b54 : ¬ v 54 := u4x3 h.g1.c160 (neg2 b7) (neg2 b11) (neg2 b52)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  exact u5x5 h.g42.c5602 b22 b127 (neg2 b176) b54 b62

theorem d9831 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b262 : ¬ v 262 := u2x0 h.g45.c6438 b158
  have b261 : v 261 := u2x0 (d8055 v h) b262
  have b275 : v 275 := u4x1 (d9804 v h) b262 b276 b5
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b3 : v 3 := u2x1 (d8054 v h) (neg2 b261)
  have b132 : ¬ v 132 := u4x1 (d9783 v h) (neg2 b261) (neg2 b7) (neg2 b1)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b379 : ¬ v 379 := u3x0 h.g55.c7409 (neg2 b122) b50
  have b351 : ¬ v 351 := u3x0 h.g53.c7177 (neg2 b122) b50
  have b295 : ¬ v 295 := u3x0 h.g47.c6713 (neg2 b122) b50
  have b4 : ¬ v 4 := u4x3 h.g0.c1 (neg2 b1) (neg2 b2) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b6 : ¬ v 6 := u4x1 h.g3.c310 (neg2 b3) (neg2 b49) (neg2 b51)
  have b17 : ¬ v 17 := u17x0 (d9567 v h) b365 b309 b337 (neg2 b235) b269 (neg2 b7) b50 b361 b333 b305 b277 (neg2 b266) b272 (neg2 b3) b5 (neg2 b1)
  have b41 : v 41 := u4x0 (d8013 v h) b57 b17 b199
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b42 : ¬ v 42 := u4x3 h.g1.c113 (neg2 b1) (neg2 b2) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b230 : ¬ v 230 := u5x4 h.g35.c4466 b18 b127 b42 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b36 : v 36 := u5x1 h.g39.c5013 b8 b44 b52 b230
  have b20 : v 20 := u5x0 h.g39.c5036 b127 b44 b199 b60
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b212 : v 212 := u14x1 (d9349 v h) b19 (neg2 b235) b306 b309 b305 (neg2 b163) b379 b295 b351 (neg2 b3) b50 (neg2 b49) b105
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b62 : ¬ v 62 := u4x3 h.g2.c179 (neg2 b2) (neg2 b11) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5611 b22 b127 b46 b54 b62

theorem d9832 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u4x0 (d9831 v h) b18 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b168 : ¬ v 168 := u5x2 h.g39.c5033 b20 b127 b52 b60
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b163 : v 163 := u5x2 h.g39.c5024 b20 b127 b52 b60
  exact u10x10 (d9813 v h) (neg2 b163) (neg2 b17) b204 b310 b338 b366 (neg2 b199) b168 (neg2 b2) (neg2 b1)

theorem d9833 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b199 : v 199 := u4x0 (d9831 v h) b18 (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b17 : ¬ v 17 := u4x0 (d9832 v h) b18 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b61 : ¬ v 61 := u4x3 h.g2.c178 (neg2 b2) (neg2 b9) (neg2 b58)
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b51 : v 51 := u9x0 (d9731 v h) b379 b351 b352 b380 b50 (neg2 b199) (neg2 b235) b5
  have b3 : ¬ v 3 := u4x0 h.g3.c310 (neg2 b6) (neg2 b49) (neg2 b51)
  have b33 : ¬ v 33 := u4x0 h.g7.c646 (neg2 b35) (neg2 b49) (neg2 b51)
  have b41 : v 41 := u5x2 h.g33.c4194 b3 b33 b194 b230
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b20 : v 20 := u5x0 h.g39.c5042 b127 b44 b52 b60
  have b21 : v 21 := u5x0 h.g40.c5313 (neg2 b136) b45 b53 b61
  exact u4x4 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20) (neg2 b21)

theorem d9834 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : v 199 := u4x0 (d9831 v h) b18 (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b58 : v 58 := u5x4 h.g35.c4464 b18 b127 (neg2 b158) b50
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b60 : ¬ v 60 := u4x3 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b58)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b17 : ¬ v 17 := u4x0 (d9832 v h) b18 (neg2 b2) (neg2 b1)
  have b19 : v 19 := u8x1 (d9385 v h) b17 b310 b338 b366 (neg2 b235) (neg2 b199) b5
  have b163 : ¬ v 163 := u4x0 (d9833 v h) b18 (neg2 b2) (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5024 b127 b163 b52 b60
  have b168 : ¬ v 168 := u6x2 (d9805 v h) (neg2 b199) (neg2 b20) b18 (neg2 b2) (neg2 b1)
  have b132 : ¬ v 132 := u9x1 (d9810 v h) (neg2 b20) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b240 : ¬ v 240 := u9x1 (d9812 v h) (neg2 b20) b194 b310 b338 b366 (neg2 b199) (neg2 b2) (neg2 b1)
  have b36 : ¬ v 36 := u4x1 (d9352 v h) (neg2 b19) (neg2 b20) b5
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  exact u17x17 (d9379 v h) b132 (neg2 b204) (neg2 b26) b36 (neg2 b19) b60 (neg2 b7) (neg2 b20) b240 b194 b230 (neg2 b235) (neg2 b267) b168 (neg2 b49) (neg2 b2) (neg2 b1)

theorem d9835 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u3x0 (d9834 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b261 : ¬ v 261 := u8x0 (d9399 v h) b240 (neg2 b235) (neg2 b163) b168 (neg2 b49) (neg2 b2) (neg2 b1)
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b204 : ¬ v 204 := u10x0 (d9408 v h) (neg2 b18) (neg2 b158) (neg2 b7) b240 (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b25 : v 25 := u4x3 (d8020 v h) b240 b168 b204
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b323 : ¬ v 323 := u3x0 h.g50.c6947 (neg2 b132) b52
  have b295 : ¬ v 295 := u3x0 h.g48.c6715 (neg2 b132) b52
  have b34 : v 34 := u5x1 h.g36.c4582 b26 b168 b204 b240
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b51 : v 51 := u8x0 (d9339 v h) (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105
  have b33 : ¬ v 33 := u4x2 h.g1.c85 (neg2 b1) (neg2 b2) (neg2 b34)
  have b57 : ¬ v 57 := u4x2 h.g9.c758 (neg2 b49) (neg2 b51) (neg2 b59)
  have b41 : v 41 := u5x2 h.g34.c4277 b17 b33 b199 b57
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g39.c5042 b20 b127 b44 b52
  have b8 : v 8 := u5x0 h.g38.c4986 (neg2 b132) b44 b52 b230
  exact u4x4 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59) (neg2 b60)

theorem d9836 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u3x0 (d9834 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b240 : v 240 := u4x0 (d9835 v h) b199 (neg2 b2) (neg2 b1)
  have b44 : v 44 := u5x2 h.g39.c5041 b20 b127 b52 (neg2 b240)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b57 : v 57 := u5x4 h.g33.c4223 b17 b127 b41 b199
  have b51 : ¬ v 51 := u4x1 h.g9.c758 (neg2 b49) (neg2 b57) (neg2 b59)
  have b58 : ¬ v 58 := u4x3 h.g2.c169 (neg2 b1) (neg2 b2) (neg2 b57)
  have b204 : ¬ v 204 := u9x0 (d9415 v h) b58 (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b295 : ¬ v 295 := u3x0 h.g48.c6715 (neg2 b132) b52
  exact u8x8 (d9339 v h) b51 (neg2 b235) (neg2 b163) b379 b295 b351 b50 b105

theorem d9837 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u3x0 (d9836 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x0 (d9834 v h) (neg2 b2) (neg2 b1)
  have b17 : ¬ v 17 := u4x2 h.g0.c29 (neg2 b1) (neg2 b2) (neg2 b18)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b35 : v 35 := u5x1 h.g36.c4677 b5 (neg2 b163) (neg2 b199) (neg2 b235)
  have b19 : v 19 := u6x1 (d9738 v h) (neg2 b163) (neg2 b199) (neg2 b235) b17 b5
  have b34 : ¬ v 34 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b35)
  have b58 : ¬ v 58 := u4x2 h.g5.c484 (neg2 b18) (neg2 b19) (neg2 b59)
  have b26 : v 26 := u5x0 h.g36.c4599 b34 (neg2 b158) b50 b58
  have b204 : ¬ v 204 := u9x0 (d9415 v h) b58 (neg2 b18) (neg2 b7) (neg2 b235) (neg2 b163) b50 (neg2 b2) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b26)
  have b27 : ¬ v 27 := u4x3 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b26)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6523 (neg2 b235) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d9838 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b18 : v 18 := u3x0 (d9834 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : ¬ v 163 := u3x0 (d9837 v h) (neg2 b2) (neg2 b1)
  have b60 : v 60 := u5x4 h.g39.c5024 b20 b127 b163 b52
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b199 : v 199 := u3x0 (d9836 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x0 h.g4.c350 (neg2 b8) (neg2 b59) (neg2 b60)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u5x5 (d9801 v h) b6 b306 b3 (neg2 b199) (neg2 b235)

theorem d9839 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : ¬ v 5 := u3x0 (d9280 v h) (neg2 b2) (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b59 : v 59 := u3x0 (d9589 v h) (neg2 b2) (neg2 b1)
  have b7 : v 7 := u3x0 (d9757 v h) (neg2 b2) (neg2 b1)
  have b235 : v 235 := u3x0 (d9797 v h) (neg2 b2) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b49 : v 49 := u3x0 (d9830 v h) (neg2 b2) (neg2 b1)
  have b50 : ¬ v 50 := u4x3 h.g1.c141 (neg2 b1) (neg2 b2) (neg2 b49)
  have b52 : ¬ v 52 := u4x3 h.g1.c143 (neg2 b1) (neg2 b7) (neg2 b49)
  have b18 : v 18 := u3x0 (d9834 v h) (neg2 b2) (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b199 : v 199 := u3x0 (d9836 v h) (neg2 b2) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b262 : v 262 := u4x0 (d9804 v h) b275 b276 b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b163 : ¬ v 163 := u3x0 (d9837 v h) (neg2 b2) (neg2 b1)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b60 : v 60 := u5x4 h.g39.c5024 b20 b127 b163 b52
  have b240 : ¬ v 240 := u5x4 h.g39.c5023 b20 b127 b163 b52
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b8 : ¬ v 8 := u3x0 (d9838 v h) (neg2 b2) (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b132 : v 132 := u4x0 h.g38.c4853 b168 b204 b240
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b26 : ¬ v 26 := u4x3 h.g0.c57 (neg2 b1) (neg2 b2) (neg2 b25)
  have b379 : ¬ v 379 := u3x0 h.g55.c7411 (neg2 b132) b52
  have b351 : ¬ v 351 := u3x0 h.g53.c7179 (neg2 b132) b52
  have b323 : ¬ v 323 := u3x0 h.g50.c6947 (neg2 b132) b52
  have b295 : ¬ v 295 := u3x0 h.g48.c6715 (neg2 b132) b52
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b43 : ¬ v 43 := u4x0 h.g8.c742 (neg2 b44) (neg2 b59) (neg2 b60)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7169 (neg2 b235) b43
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b378 : ¬ v 378 := u3x0 h.g55.c7401 (neg2 b235) b43
  exact u9x9 (d8417 v h) b43 (neg2 b199) b322 b350 b378 b376 b348 b320 b85

theorem d9840 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 52 ∨ v 4 ∨ v 306 ∨ v 230 ∨ v 225 ∨ ¬ v 8 ∨ v 3 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b53 : v 53 := u8x0 (d9774 v h) (neg2 b244) b89 b51 (neg2 b163) b379 b351 b323
  have b10 : ¬ v 10 := u4x1 h.g3.c327 (neg2 b8) (neg2 b52) (neg2 b53)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b37 : ¬ v 37 := u4x1 h.g7.c663 (neg2 b36) (neg2 b52) (neg2 b53)
  have b9 : ¬ v 9 := u4x1 h.g1.c116 (neg2 b1) (neg2 b41) (neg2 b45)
  exact u5x5 h.g39.c5153 b9 b37 b153 b189 (neg2 b244)

theorem d9841 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 93 ∨ v 58 ∨ v 59 ∨ v 155 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3489 (neg2 b157) (neg2 b96) b58

theorem d9842 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 57 ∨ v 58 ∨ ¬ v 208 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d9844 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 21 ∨ ¬ v 208 ∨ v 155 ∨ v 50 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b205 : ¬ v 205 := u2x0 h.g29.c3789 b90
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  exact u2x2 h.g29.c3805 (neg2 b207) b92

theorem d9845 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 189 ∨ ¬ v 208 ∨ v 51 ∨ ¬ v 52 ∨ v 155 ∨ v 306 ∨ v 225 ∨ v 50 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 3 ∨ v 7 ∨ v 365 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b21 : ¬ v 21 := u7x2 (d9533 v h) b225 b9 b189 b153 (neg2 b20) b7
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c663 (neg2 b36) (neg2 b37) (neg2 b52)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b75 : ¬ v 75 := u7x0 (d9844 v h) b21 (neg2 b208) b155 b50 b18 b2
  have b56 : v 56 := u5x4 h.g19.c2630 b51 b53 b74 b75
  have b76 : v 76 := u5x4 h.g19.c2628 b51 b53 b74 b75
  have b16 : ¬ v 16 := u4x1 h.g4.c330 (neg2 b8) (neg2 b52) (neg2 b56)
  have b368 : v 368 := u5x4 h.g54.c7323 (neg2 b76) b365 b366 b367
  have b256 : ¬ v 256 := u3x1 h.g49.c6825 (neg2 b308) b16
  exact u2x2 h.g54.c7315 (neg2 b368) b256

theorem d9846 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 27 ∨ v 204 ∨ v 240 ∨ ¬ v 41 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d9847 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 189 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 6 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d9848 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 204 ∨ v 240 ∨ v 230 ∨ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b244 : ¬ v 244 := u12x0 (d9840 v h) (neg2 b52) b4 b306 b230 b225 (neg2 b8) b3 (neg2 b163) b49 b7 (neg2 b1)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b189 : v 189 := u16x1 (d9845 v h) b9 (neg2 b208) b51 (neg2 b52) b155 b306 b225 b50 (neg2 b8) (neg2 b20) b3 b7 b365 b18 b2
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b75 : ¬ v 75 := u7x0 (d9844 v h) b21 (neg2 b208) b155 b50 b18 b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9850 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 59 ∨ v 159 ∨ v 160 ∨ v 57 ∨ v 113 ∨ v 35 ∨ v 114 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3522 (neg2 b96) b59
  have b116 : ¬ v 116 := u3x0 h.g23.c3224 (neg2 b96) b57
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d9851 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 159 ∨ ¬ v 248 ∨ v 160 ∨ v 57 ∨ v 113 ∨ v 35 ∨ v 114 ∨ ¬ v 163 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b96 : ¬ v 96 := u9x0 (d9850 v h) b59 b159 b160 b57 b113 b35 b114 (neg2 b163)
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b246 : v 246 := u4x2 h.g32.c4070 (neg2 b248) b245 b247
  have b95 : v 95 := u2x1 h.g32.c4054 (neg2 b246)
  have b161 : ¬ v 161 := u3x0 h.g26.c3514 (neg2 b95) b59
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d9852 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 58 ∨ v 93 ∨ v 155 ∨ v 50 ∨ v 49 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b381 : ¬ v 381 := u2x0 h.g55.c7423 b256
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u3x1 h.g25.c3480 (neg2 b156) b50
  exact u4x4 h.g19.c2411 b89 b90 b91 b92

theorem d9853 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 160 ∨ v 29 ∨ v 21 ∨ v 57 ∨ ¬ v 78 ∨ v 113 ∨ v 313 ∨ v 35 ∨ ¬ v 27 ∨ ¬ v 26 ∨ v 50 ∨ ¬ v 168 ∨ v 114 ∨ ¬ v 163 ∨ v 49 ∨ v 281 ∨ v 19 ∨ ¬ v 17 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b75 : ¬ v 75 := u7x0 (d9844 v h) b21 (neg2 b208) b155 b50 b18 b2
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b248 : v 248 := u2x1 h.g49.c6884 (neg2 b316)
  have b244 : ¬ v 244 := u3x1 h.g49.c6889 (neg2 b316) b29
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b284 : ¬ v 284 := u2x0 h.g47.c6619 b244
  have b159 : ¬ v 159 := u3x0 h.g26.c3494 (neg2 b73) b19
  have b283 : v 283 := u5x3 h.g47.c6627 (neg2 b73) b281 b282 b284
  have b59 : v 59 := u9x0 (d9851 v h) b159 (neg2 b248) b160 b57 b113 b35 b114 (neg2 b163)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b95 : v 95 := u7x0 (d9852 v h) b58 b93 b155 b50 b49 b2
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b23 : v 23 := u3x2 h.g47.c6617 (neg2 b283) (neg2 b216)
  exact u4x4 h.g0.c34 (neg2 b1) (neg2 b13) (neg2 b17) (neg2 b23)

theorem d9854 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 355 ∨ v 57 ∨ v 113 ∨ v 214 ∨ v 114 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b115 : ¬ v 115 := u3x0 h.g23.c3216 (neg2 b95) b57
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  exact u2x2 h.g30.c3855 (neg2 b215) b92

theorem d9855 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 244 ∨ v 241 ∨ ¬ v 37 ∨ v 57 ∨ v 113 ∨ v 9 ∨ v 155 ∨ v 25 ∨ ¬ v 26 ∨ v 50 ∨ v 114 ∨ ¬ v 163 ∨ v 49 ∨ ¬ v 34 ∨ v 74 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b95 : ¬ v 95 := u7x0 (d9854 v h) b355 b57 b113 b214 b114 b49
  have b242 : ¬ v 242 := u2x0 h.g32.c4029 b95
  have b58 : v 58 := u7x1 (d9852 v h) b95 b93 b155 b50 b49 b2
  have b243 : v 243 := u4x3 h.g32.c4045 (neg2 b244) b241 b242
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b68 : ¬ v 68 := u3x1 h.g32.c4038 (neg2 b243) b9
  have b63 : v 63 := u5x3 h.g21.c2960 b59 b61 b74 (neg2 b96)
  have b31 : v 31 := u5x3 h.g13.c1578 b25 b29 b66 b68
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d9856 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 78 ∨ v 113 ∨ v 9 ∨ v 25 ∨ ¬ v 27 ∨ v 204 ∨ v 240 ∨ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 114 ∨ v 153 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 281 ∨ v 273 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b189 : ¬ v 189 := u6x1 (d9847 v h) b57 (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b21 : ¬ v 21 := u7x2 (d9533 v h) b225 b9 b189 b153 (neg2 b20) b7
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b275 : ¬ v 275 := u21x0 (d9853 v h) b160 b29 b21 b57 (neg2 b78) b113 b313 b35 (neg2 b27) (neg2 b26) b50 (neg2 b168) b114 (neg2 b163) b49 b281 b19 (neg2 b17) b18 (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b59 : v 59 := u17x0 (d9855 v h) (neg2 b244) b241 (neg2 b37) b57 b113 b9 b155 b25 (neg2 b26) b50 b114 (neg2 b163) b49 (neg2 b34) b74 b2
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b95 : v 95 := u7x0 (d9852 v h) b58 b93 b155 b50 b49 b2
  exact u7x7 (d9854 v h) (neg2 b95) b355 b57 b113 b214 b114 b49

theorem d9857 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 326 ∨ v 354 ∨ v 382 ∨ v 60 ∨ v 59 ∨ ¬ v 57 ∨ ¬ v 36 ∨ v 9 ∨ v 155 ∨ v 204 ∨ v 240 ∨ ¬ v 41 ∨ v 225 ∨ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ v 153 ∨ v 132 ∨ ¬ v 34 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inl z))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b21 : ¬ v 21 := u4x1 h.g5.c411 (neg2 b20) (neg2 b36) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b75 : ¬ v 75 := u7x0 (d9844 v h) b21 (neg2 b208) b155 b50 b18 b2
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b93 : v 93 := u9x5 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b356 b328 b384
  exact u3x3 h.g22.c3134 (neg2 b105) (neg2 b93) b59

theorem d9858 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 93 ∨ v 355 ∨ v 354 ∨ v 155 ∨ v 50 ∨ v 49 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b58 : ¬ v 58 := fun z => rejected (Or.inl z)
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b213 : ¬ v 213 := u2x0 h.g30.c3839 b89
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b95 : v 95 := u7x0 (d9852 v h) b58 b93 b155 b50 b49 b2
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b156 : ¬ v 156 := u3x0 h.g25.c3481 (neg2 b95) b58
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b215 : v 215 := u4x3 h.g30.c3863 (neg2 b216) b213 b214
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  exact u2x2 h.g30.c3855 (neg2 b215) b92

theorem d9859 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 61 ∨ v 29 ∨ ¬ v 58 ∨ v 59 ∨ v 9 ∨ v 25 ∨ ¬ v 26 ∨ v 74 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b96 : v 96 := u2x1 h.g32.c4037 (neg2 b243)
  have b68 : ¬ v 68 := u3x1 h.g32.c4038 (neg2 b243) b9
  have b63 : v 63 := u5x3 h.g21.c2960 b59 b61 b74 (neg2 b96)
  have b31 : v 31 := u5x3 h.g13.c1578 b25 b29 b66 b68
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d9860 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 58 ∨ ¬ v 244 ∨ v 59 ∨ ¬ v 78 ∨ v 9 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 74 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b241 : ¬ v 241 := u3x0 h.g32.c4025 (neg2 b78) b29
  have b243 : ¬ v 243 := u10x0 (d9859 v h) b61 b29 (neg2 b58) b59 b9 b25 (neg2 b26) b74 b66
  have b242 : v 242 := u4x2 h.g32.c4045 (neg2 b244) b241 b243
  have b95 : v 95 := u2x1 h.g32.c4029 (neg2 b242)
  have b67 : ¬ v 67 := u3x1 h.g32.c4030 (neg2 b242) b9
  have b64 : v 64 := u5x4 h.g21.c2958 b59 b61 b74 (neg2 b95)
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  exact u4x4 h.g7.c601 (neg2 b26) (neg2 b32) (neg2 b58) (neg2 b64)

theorem d9861 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 240 ∨ v 230 ∨ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 298 ∨ v 281 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b52 : ¬ v 52 := u16x0 (d9848 v h) b204 b240 b230 b50 (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b273 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4923 b7 (neg2 b168) b52 b225
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b78 : v 78 := u8x0 (d9229 v h) b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b57 : v 57 := u23x0 (d9856 v h) (neg2 b78) b113 b9 b25 (neg2 b27) b204 b240 b50 (neg2 b168) (neg2 b20) b114 b153 (neg2 b163) b49 b7 b281 b273 b19 (neg2 b17) (neg2 b34) b18 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b208 : ¬ v 208 := u22x0 (d9857 v h) b326 b354 b382 b60 b59 (neg2 b57) (neg2 b36) b9 b155 b204 b240 (neg2 b41) b225 b50 (neg2 b168) (neg2 b20) b153 b132 (neg2 b34) b18 b2
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b300 : ¬ v 300 := u2x0 h.g48.c6752 b208
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b93 : ¬ v 93 := u4x0 h.g48.c6760 b298 b299 b300
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b58 : v 58 := u8x0 (d9858 v h) b93 b355 b354 b155 b50 b49 b2
  have b37 : ¬ v 37 := u11x0 (d9860 v h) (neg2 b58) (neg2 b244) b59 (neg2 b78) b9 b25 (neg2 b26) (neg2 b34) b74 b66
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b319 : ¬ v 319 := u3x0 h.g50.c6914 (neg2 b244) b37
  have b375 : ¬ v 375 := u3x0 h.g55.c7378 (neg2 b244) b37
  have b347 : ¬ v 347 := u3x0 h.g52.c7146 (neg2 b244) b37
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9862 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 155 ∨ ¬ v 36 ∨ ¬ v 204 ∨ v 50 ∨ ¬ v 20 ∨ v 114 ∨ ¬ v 163 ∨ v 49 ∨ v 298 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b214 : ¬ v 214 := u2x0 h.g30.c3847 b90
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b95 : ¬ v 95 := u7x0 (d9854 v h) b355 b57 b113 b214 b114 b49
  exact u7x7 (d9852 v h) b95 b58 b93 b155 b50 b49 b2

theorem d9863 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 44 ∨ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 298 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b36 : v 36 := u5x1 h.g38.c4929 b7 b44 (neg2 b204) b225
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b59 : v 59 := u14x0 (d9862 v h) b155 (neg2 b36) (neg2 b204) b50 (neg2 b20) b114 (neg2 b163) b49 b298 (neg2 b17) (neg2 b34) (neg2 b127) b2
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  exact u4x4 (d9126 v h) b60 b57 (neg2 b204) (neg2 b168)

theorem d9864 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 208 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  exact u5x5 h.g40.c5200 b10 b122 b45 (neg2 b208) b230

theorem d9865 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 298 ∨ v 295 ∨ v 281 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b295 : ¬ v 295 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b204 : ¬ v 204 := u13x0 (d9863 v h) b44 b50 (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b298 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b240 : v 240 := u17x1 (d9861 v h) b204 b230 b50 (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b298 b281 b273 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b189 : v 189 := u16x1 (d9845 v h) b9 (neg2 b208) b51 (neg2 b52) b155 b306 b225 b50 (neg2 b8) (neg2 b20) b3 b7 b365 b18 b2
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9866 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ ¬ v 248 ∨ v 160 ∨ ¬ v 208 ∨ v 113 ∨ v 205 ∨ ¬ v 37 ∨ v 21 ∨ v 155 ∨ v 35 ∨ v 43 ∨ v 57 ∨ v 114 ∨ ¬ v 163 ∨ ¬ v 34 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b245 : ¬ v 245 := u2x0 h.g32.c4046 b93
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b159 : v 159 := u9x1 (d9851 v h) b59 (neg2 b248) b160 b57 b113 b35 b114 (neg2 b163)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b105 : ¬ v 105 := u3x0 h.g22.c3132 (neg2 b85) b43
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b58 : v 58 := u7x2 (d9841 v h) (neg2 b107) b93 b59 b155 b18 b2
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b247 : v 247 := u4x3 h.g32.c4070 (neg2 b248) b245 b246
  have b96 : ¬ v 96 := u3x1 h.g29.c3812 (neg2 b207) b61
  exact u2x2 h.g32.c4062 (neg2 b247) b96

theorem d9867 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 58 ∨ v 367 ∨ v 53 ∨ v 155 ∨ v 51 ∨ v 93 ∨ v 365 ∨ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : ¬ v 93 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b254 : ¬ v 254 := u2x0 h.g33.c4104 b94
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b96 : v 96 := u4x3 h.g20.c2736 b93 b94 b95
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b368 : ¬ v 368 := u2x0 h.g54.c7315 b256
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  exact u5x5 h.g19.c2628 b51 b53 b74 b75 b76

theorem d9868 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 57 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 136 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b189 : ¬ v 189 := u6x1 (d9847 v h) b57 (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b324 : ¬ v 324 := u3x0 h.g50.c6954 (neg2 b163) b51
  have b380 : ¬ v 380 := u3x0 h.g55.c7418 (neg2 b163) b51
  have b352 : ¬ v 352 := u3x0 h.g53.c7186 (neg2 b163) b51
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b21 : ¬ v 21 := u7x2 (d9533 v h) b225 b9 b189 b153 (neg2 b20) b7
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b244 : ¬ v 244 := u8x1 (d9774 v h) b53 b89 b51 (neg2 b163) b379 b351 b323
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b208 : v 208 := u4x2 h.g39.c5097 b136 b172 b244
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b367 : ¬ v 367 := u3x0 h.g54.c7312 (neg2 b208) b21
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b59 : v 59 := u17x0 (d9866 v h) (neg2 b248) b160 (neg2 b208) b113 b205 (neg2 b37) b21 b155 b35 b43 b57 b114 (neg2 b163) (neg2 b34) b18 b2
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b95 : v 95 := u10x0 (d9867 v h) b58 b367 b53 b155 b51 b93 b365 b18 b2
  have b356 : v 356 := u4x3 h.g53.c7224 (neg2 b95) b354 b355
  have b214 : v 214 := u7x4 (d9854 v h) (neg2 b95) b355 b57 b113 b114 b49
  have b216 : v 216 := u2x1 h.g53.c7216 (neg2 b356)
  have b14 : v 14 := u3x2 h.g30.c3849 (neg2 b214) (neg2 b70)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d9869 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 113 ∨ v 314 ∨ v 315 ∨ ¬ v 26 ∨ ¬ v 244 ∨ v 44 ∨ ¬ v 41 ∨ ¬ v 50 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b78 : v 78 := u8x0 (d9229 v h) b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b53 : v 53 := u8x0 (d9774 v h) (neg2 b244) b89 b51 (neg2 b163) b379 b351 b323
  have b316 : v 316 := u5x4 h.g49.c6892 (neg2 b78) b313 b314 b315
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  exact u3x3 h.g49.c6889 (neg2 b316) (neg2 b244) b29

theorem d9870 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 52 ∨ ¬ v 244 ∨ ¬ v 168 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6964 (neg2 b244) b53
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9871 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 4 ∨ ¬ v 26 ∨ v 230 ∨ ¬ v 244 ∨ v 59 ∨ ¬ v 204 ∨ v 189 ∨ ¬ v 41 ∨ ¬ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b52 : ¬ v 52 := u12x1 (d9840 v h) (neg2 b244) b4 b306 b230 b225 (neg2 b8) b3 (neg2 b163) b49 b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b27 : ¬ v 27 := u14x0 (d9869 v h) b113 b314 b315 (neg2 b26) (neg2 b244) b44 (neg2 b41) (neg2 b50) (neg2 b163) b49 b7 (neg2 b5) (neg2 b1)
  have b51 : v 51 := u5x3 h.g37.c4789 b27 b132 (neg2 b163) b59
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  exact u5x5 h.g39.c5153 b9 b37 b153 b189 (neg2 b244)

theorem d9872 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 6 ∨ ¬ v 163 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  exact u4x4 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b51) (neg2 b52)

theorem d9873 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 240 ∨ ¬ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 136 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b41 : v 41 := u4x2 (d7992 v h) b3 b57 b49
  have b189 : ¬ v 189 := u6x1 (d9847 v h) b57 (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b204 : v 204 := u15x0 (d9868 v h) b57 b240 (neg2 b50) (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b26 : ¬ v 26 := u19x2 (d9871 v h) b225 b4 b230 (neg2 b244) b59 (neg2 b204) b189 (neg2 b41) (neg2 b50) (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 (neg2 b17) (neg2 b5) (neg2 b34) (neg2 b1)
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b9 : v 9 := u5x0 h.g39.c5153 b37 b153 b189 (neg2 b244)
  have b25 : v 25 := u8x5 (d9229 v h) b78 b114 b44 b113 (neg2 b41) b7 (neg2 b1)
  have b51 : ¬ v 51 := u4x2 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b53)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  exact u5x5 h.g37.c4789 b27 b132 (neg2 b163) b51 b59

theorem d9874 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ v 204 ∨ v 240 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d9875 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 11 ∨ v 9 ∨ ¬ v 26 ∨ v 204 ∨ v 240 ∨ v 225 ∨ v 153 ∨ v 132 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b30 : ¬ v 30 := u4x1 h.g6.c515 (neg2 b26) (neg2 b34) (neg2 b38)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d9876 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 50 ∨ ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 136 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b57 : v 57 := u14x0 (d9873 v h) b240 (neg2 b50) (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b204 : ¬ v 204 := u10x9 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d9877 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 136 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b50 : v 50 := u16x0 (d9865 v h) (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b298 b295 b281 b273 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b240 : v 240 := u13x0 (d9876 v h) (neg2 b50) (neg2 b168) (neg2 b20) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b36 : ¬ v 36 := u4x1 h.g7.c653 (neg2 b34) (neg2 b50) (neg2 b52)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b289 : ¬ v 289 := u3x0 h.g47.c6665 (neg2 b168) b36
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b291 : ¬ v 291 := u3x0 h.g47.c6681 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b57 : v 57 := u6x0 (d9847 v h) (neg2 b189) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163)
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g8.c673 (neg2 b33) (neg2 b34) (neg2 b57)
  have b356 : ¬ v 356 := u13x0 (d7823 v h) (neg2 b33) b375 b347 b319 b291 (neg2 b1) (neg2 b275) (neg2 b57) b373 b345 b289 b317
  have b384 : ¬ v 384 := u13x0 (d7825 v h) (neg2 b33) b375 b347 b319 b291 (neg2 b1) (neg2 b275) (neg2 b57) b373 b345 b289 b317
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b238 : ¬ v 238 := u2x0 h.g31.c4004 b95
  have b239 : ¬ v 239 := u2x0 h.g32.c4012 b96
  exact u5x5 h.g32.c4020 (neg2 b240) b236 b237 b238 b239

theorem d9878 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 369 ∨ v 341 ∨ v 313 ∨ v 342 ∨ v 314 ∨ v 370 ∨ ¬ v 244 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inl z))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b316 : ¬ v 316 := u3x0 h.g49.c6889 (neg2 b244) b29
  have b372 : ¬ v 372 := u3x0 h.g54.c7353 (neg2 b244) b29
  have b344 : ¬ v 344 := u3x0 h.g52.c7121 (neg2 b244) b29
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 (d7898 v h) b80 b78 b79 b7

theorem d9879 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 136 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b168 : ¬ v 168 := u12x0 (d9877 v h) (neg2 b20) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b240 : ¬ v 240 := u3x1 h.g46.c6557 (neg2 b276) b7
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b320 : ¬ v 320 := u3x0 h.g50.c6921 (neg2 b127) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b350 : ¬ v 350 := u3x0 h.g52.c7171 (neg2 b244) b45
  have b378 : ¬ v 378 := u3x0 h.g55.c7403 (neg2 b244) b45
  have b322 : ¬ v 322 := u3x0 h.g50.c6939 (neg2 b244) b45
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d9880 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 41 ∨ v 225 ∨ ¬ v 26 ∨ v 240 ∨ v 20 ∨ ¬ v 163 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d9881 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 168 ∨ ¬ v 36 ∨ ¬ v 204 ∨ v 50 ∨ ¬ v 163 ∨ v 49 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b60 : v 60 := u4x0 (d9126 v h) b57 (neg2 b204) (neg2 b168)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  exact u8x8 (d9858 v h) b58 b93 b355 b354 b155 b50 b49 b2

theorem d9882 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 276 ∨ ¬ v 36 ∨ v 339 ∨ ¬ v 204 ∨ v 50 ∨ ¬ v 163 ∨ v 49 ∨ v 337 ∨ v 298 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b298 : ¬ v 298 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b57 : v 57 := u9x0 (d9881 v h) (neg2 b168) (neg2 b36) (neg2 b204) b50 (neg2 b163) b49 (neg2 b34) b2
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b326 : ¬ v 326 := u3x0 h.g50.c6971 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b60 : v 60 := u10x0 (d9191 v h) b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)
  have b58 : ¬ v 58 := u4x2 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b60)
  have b93 : v 93 := u8x1 (d9858 v h) b58 b355 b354 b155 b50 b49 b2
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b63 : v 63 := u8x3 (d8729 v h) b18 (neg2 b93) b155 (neg2 b107) b154 b59 (neg2 b158)
  have b340 : v 340 := u5x4 h.g52.c7091 (neg2 b75) b337 b338 b339
  have b13 : ¬ v 13 := u4x1 h.g2.c174 (neg2 b1) (neg2 b57) (neg2 b63)
  have b252 : v 252 := u2x1 h.g51.c7083 (neg2 b340)
  exact u3x3 h.g46.c6559 (neg2 b276) (neg2 b252) b13

theorem d9883 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 240 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b20 : ¬ v 20 := u11x0 (d9879 v h) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b298 : ¬ v 298 := u2x0 h.g48.c6736 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b204 : v 204 := u12x0 (d9880 v h) (neg2 b41) b225 (neg2 b26) b240 b20 (neg2 b163) b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b168 : ¬ v 168 := u14x0 (d9882 v h) (neg2 b276) (neg2 b36) b339 (neg2 b204) b50 (neg2 b163) b49 b337 b298 (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g41.c5332 b21 b37 b45 b199 b235

theorem d9884 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 240 ∨ v 20 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b27 : v 27 := u5x0 h.g37.c4808 (neg2 b127) (neg2 b163) b204 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  exact u12x12 (d9880 v h) b204 (neg2 b41) b225 (neg2 b26) b240 b20 (neg2 b163) b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)

theorem d9885 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 29 ∨ ¬ v 244 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inl z))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  exact u12x12 (d9878 v h) b29 b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7

theorem d9886 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 53 ∨ ¬ v 36 ∨ ¬ v 168 ∨ ¬ v 244 ∨ ¬ v 204 ∨ ¬ v 50 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b25 : v 25 := u10x0 (d9885 v h) b342 b314 b370 b315 b343 b371 b29 (neg2 b244) b7
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  exact u12x12 (d9878 v h) b29 b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7

theorem d9887 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 271 ∨ v 370 ∨ v 314 ∨ v 342 ∨ v 37 ∨ ¬ v 8 ∨ ¬ v 244 ∨ ¬ v 204 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b9 : v 9 := u5x0 h.g39.c5153 b37 b153 b189 (neg2 b244)
  exact u4x4 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27) (neg2 b29)

theorem d9888 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 240 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : ¬ v 20 := u11x0 (d9879 v h) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b204 : v 204 := u10x0 (d9884 v h) b240 b20 (neg2 b163) b49 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b50 : v 50 := u9x0 (d9883 v h) b240 (neg2 b163) b49 b7 b18 b235 b199 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b26 : ¬ v 26 := u11x0 (d9886 v h) (neg2 b53) (neg2 b36) (neg2 b168) (neg2 b244) (neg2 b204) (neg2 b50) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b27 : ¬ v 27 := u13x0 (d9887 v h) (neg2 b271) b370 b314 b342 b37 (neg2 b8) (neg2 b244) (neg2 b204) (neg2 b6) b7 (neg2 b5) (neg2 b1)
  have b51 : v 51 := u5x3 h.g37.c4796 b27 b132 b43 b240
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9889 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g41.c5332 b21 b37 b45 b199 b235

theorem d9891 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 8 ∨ ¬ v 36 ∨ v 194 ∨ ¬ v 25 ∨ v 168 ∨ ¬ v 41 ∨ ¬ v 244 ∨ ¬ v 50 ∨ v 240 ∨ v 132 ∨ ¬ v 34 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b45 : v 45 := u5x2 h.g40.c5198 b10 b122 b194 (neg2 b244)
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  exact u4x4 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41) (neg2 b45)

theorem d9892 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5347 b29 b132 b168 b53 b240

theorem d9893 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 25 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 244 ∨ v 367 ∨ v 339 ∨ v 365 ∨ v 337 ∨ ¬ v 17 ∨ v 338 ∨ v 366 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b340 : ¬ v 340 := u3x0 h.g51.c7088 (neg2 b244) b21
  have b368 : ¬ v 368 := u3x0 h.g54.c7320 (neg2 b244) b21
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d9894 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b20 : ¬ v 20 := u11x0 (d9879 v h) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b50 : v 50 := u9x0 (d9883 v h) b240 (neg2 b163) b49 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u10x0 (d9884 v h) b240 b20 (neg2 b163) b49 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b168 : ¬ v 168 := u9x0 (d9888 v h) b240 (neg2 b163) b49 b7 b18 b235 b199 (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b29 : ¬ v 29 := u13x0 (d9893 v h) (neg2 b25) b43 (neg2 b41) (neg2 b244) b367 b339 b365 b337 (neg2 b17) b338 b366 b74
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9895 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b20 : ¬ v 20 := u11x0 (d9879 v h) (neg2 b163) b49 b7 b136 (neg2 b17) (neg2 b34) (neg2 b127) b18 b272 (neg2 b1)
  have b240 : v 240 := u8x0 (d9894 v h) (neg2 b163) b49 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b36 : v 36 := u5x1 h.g39.c5080 b20 (neg2 b168) b199 (neg2 b240)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b50 : ¬ v 50 := u4x2 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b52)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9896 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 36 ∨ v 328 ∨ v 326 ∨ ¬ v 189 ∨ ¬ v 168 ∨ ¬ v 34 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  exact u4x4 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58) (neg2 b60)

theorem d9897 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 155 ∨ v 328 ∨ ¬ v 208 ∨ v 204 ∨ ¬ v 41 ∨ ¬ v 20 ∨ v 225 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 132 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b57 : v 57 := u8x0 (d9896 v h) (neg2 b36) b328 b326 (neg2 b189) (neg2 b168) (neg2 b34) (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  exact u22x22 (d9857 v h) (neg2 b208) b326 b354 b382 b60 b59 (neg2 b57) (neg2 b36) b9 b155 b204 b240 (neg2 b41) b225 b50 (neg2 b168) (neg2 b20) b153 b132 (neg2 b34) b18 b2

theorem d9898 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 52 ∨ v 75 ∨ v 328 ∨ ¬ v 37 ∨ v 326 ∨ ¬ v 189 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 163 ∨ ¬ v 34 ∨ v 74 ∨ v 235 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b64 : v 64 := u5x4 h.g21.c2955 b59 b61 b74 b75
  have b56 : ¬ v 56 := u4x1 h.g9.c778 (neg2 b52) (neg2 b60) (neg2 b64)
  have b24 : ¬ v 24 := u4x1 h.g6.c498 (neg2 b20) (neg2 b60) (neg2 b64)
  have b40 : ¬ v 40 := u4x1 h.g8.c685 (neg2 b34) (neg2 b58) (neg2 b64)
  exact u5x5 h.g44.c6295 b24 b40 b163 b56 b235

theorem d9899 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 41 ∨ ¬ v 20 ∨ v 225 ∨ v 230 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 163 ∨ v 7 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 18 ∨ v 235 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b6 : v 6 := u5x0 h.g37.c4763 b35 b43 b194 b230
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b75 : ¬ v 75 := u7x0 (d9844 v h) b21 (neg2 b208) b155 b50 b18 b2
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b36 : ¬ v 36 := u17x0 (d9897 v h) b155 b328 (neg2 b208) b204 (neg2 b41) (neg2 b20) b225 b50 (neg2 b168) b240 b132 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b57 : v 57 := u16x0 (d9898 v h) (neg2 b52) b75 b328 (neg2 b37) b326 (neg2 b189) (neg2 b27) (neg2 b20) (neg2 b26) (neg2 b168) b163 (neg2 b34) b74 b235 (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9900 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 306 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 315 ∨ v 343 ∨ v 371 ∨ ¬ v 244 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 8 ∨ v 163 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9901 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b3 : ¬ v 3 := u4x0 h.g2.c199 (neg2 b8) (neg2 b17) (neg2 b20)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b204 : v 204 := u17x0 (d9899 v h) (neg2 b41) (neg2 b20) b225 b230 b50 (neg2 b168) b240 b163 b7 b273 (neg2 b17) (neg2 b34) (neg2 b127) b18 b235 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b36 : v 36 := u5x1 h.g38.c4920 b7 (neg2 b168) (neg2 b204) b225
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b27 : ¬ v 27 := u18x0 (d9900 v h) b306 b342 b314 b370 b315 b343 b371 (neg2 b244) (neg2 b20) (neg2 b26) (neg2 b8) b163 b7 b18 b235 b199 (neg2 b1)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b189 : v 189 := u7x3 (d9533 v h) b225 b9 (neg2 b21) b153 (neg2 b20) b7
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9902 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 204 ∨ v 306 ∨ v 342 ∨ v 370 ∨ v 20 ∨ v 225 ∨ v 230 ∨ ¬ v 26 ∨ v 240 ∨ v 163 ∨ v 49 ∨ v 7 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b22 : v 22 := u5x0 h.g42.c5640 b38 b163 b199 (neg2 b248)
  have b6 : v 6 := u5x0 h.g37.c4763 b35 b43 b194 b230
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d9903 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 204 ∨ v 4 ∨ v 230 ∨ v 240 ∨ v 132 ∨ v 273 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d9904 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 248 ∨ v 194 ∨ ¬ v 43 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  exact u5x5 h.g41.c5523 b12 b122 b46 b194 (neg2 b248)

theorem d9905 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 275 ∨ v 153 ∨ ¬ v 43 ∨ ¬ v 3 ∨ v 204 ∨ ¬ v 36 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 132 ∨ v 19 ∨ v 106 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : ¬ v 11 := u7x0 (d9904 v h) (neg2 b248) b194 (neg2 b43) (neg2 b3) (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b57 : v 57 := u8x0 (d9896 v h) (neg2 b36) b328 b326 (neg2 b189) (neg2 b168) (neg2 b34) (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b93 : v 93 := u8x1 (d9858 v h) b58 b355 b354 b155 b50 b49 b2
  have b105 : ¬ v 105 := u3x0 h.g22.c3134 (neg2 b93) b59
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b72 : v 72 := u5x4 h.g9.c858 b2 b9 b11 b71
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  exact u3x3 h.g24.c3285 (neg2 b126) (neg2 b72) b6

theorem d9906 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 43 ∨ v 204 ∨ v 240 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d9907 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 43 ∨ v 204 ∨ v 240 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d9908 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 46 ∨ ¬ v 38 ∨ v 204 ∨ ¬ v 26 ∨ v 240 ∨ v 132 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  exact u5x5 h.g41.c5359 b29 b132 b45 b204 b240

theorem d9909 (v : Nat → Prop) (h : Inputs v) : v 153 ∨ ¬ v 3 ∨ v 204 ∨ ¬ v 36 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 163 ∨ v 49 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b153 : ¬ v 153 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b43 : v 43 := u10x0 (d9903 v h) b6 b204 b4 b230 b240 b132 b273 (neg2 b127) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b275 : ¬ v 275 := u17x1 (d9905 v h) b9 b153 (neg2 b43) (neg2 b3) b204 (neg2 b36) b50 (neg2 b168) b240 b49 b132 b19 b106 (neg2 b34) (neg2 b127) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b38 : v 38 := u5x1 h.g41.c5480 b11 b153 (neg2 b212) b225
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b37 : ¬ v 37 := u8x0 (d9908 v h) (neg2 b46) (neg2 b38) b204 (neg2 b26) b240 b132 (neg2 b34)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g9.c858 b2 b9 b11 b71 b72

theorem d9910 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 37 ∨ v 328 ∨ ¬ v 208 ∨ ¬ v 153 ∨ v 326 ∨ ¬ v 36 ∨ v 50 ∨ ¬ v 168 ∨ v 49 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b58 : v 58 := u8x0 (d9858 v h) b93 b355 b354 b155 b50 b49 b2
  have b60 : ¬ v 60 := u4x3 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9911 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 11 ∨ v 9 ∨ v 123 ∨ v 6 ∨ v 19 ∨ ¬ v 127 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b72 : v 72 := u5x4 h.g9.c858 b2 b9 b11 b71
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  exact u3x3 h.g24.c3285 (neg2 b126) (neg2 b72) b6

theorem d9912 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 105 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 155 ∨ ¬ v 26 ∨ v 50 ∨ ¬ v 168 ∨ v 49 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b93 : ¬ v 93 := u3x1 h.g22.c3134 (neg2 b105) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  exact u8x8 (d9858 v h) b58 b93 b355 b354 b155 b50 b49 b2

theorem d9913 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 189 ∨ ¬ v 248 ∨ v 194 ∨ v 11 ∨ ¬ v 36 ∨ v 225 ∨ ¬ v 8 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : v 38 := u5x1 h.g41.c5495 b11 b46 b189 b225
  have b12 : v 12 := u5x0 h.g41.c5523 b122 b46 b194 (neg2 b248)
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d9914 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 57 ∨ ¬ v 153 ∨ v 11 ∨ v 9 ∨ v 361 ∨ v 333 ∨ v 305 ∨ ¬ v 3 ∨ ¬ v 36 ∨ v 50 ∨ ¬ v 168 ∨ v 163 ∨ v 49 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b153 : v 153 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b189 : ¬ v 189 := u8x4 (d9896 v h) b57 (neg2 b36) b328 b326 (neg2 b168) (neg2 b34) (neg2 b158)
  have b37 : ¬ v 37 := u12x1 (d9910 v h) b57 b328 (neg2 b208) (neg2 b153) b326 (neg2 b36) b50 (neg2 b168) b49 (neg2 b34) b2
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b45 : v 45 := u5x2 h.g40.c5173 b9 b37 (neg2 b208) b225
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b46 : v 46 := u9x0 (d9913 v h) b189 (neg2 b248) b194 b11 (neg2 b36) b225 (neg2 b8) b122
  have b22 : ¬ v 22 := u4x1 h.g5.c443 (neg2 b21) (neg2 b45) (neg2 b46)
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d9915 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 212 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 204 ∨ v 230 ∨ v 240 ∨ v 132 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : v 12 := u5x0 h.g41.c5525 b122 b46 (neg2 b212) b230
  have b30 : v 30 := u5x0 h.g42.c5684 b132 b46 b204 b240
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d9916 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 46 ∨ ¬ v 212 ∨ ¬ v 244 ∨ v 11 ∨ v 369 ∨ v 341 ∨ ¬ v 25 ∨ v 204 ∨ v 342 ∨ v 370 ∨ ¬ v 26 ∨ v 240 ∨ v 163 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b372 : ¬ v 372 := u3x0 h.g54.c7353 (neg2 b244) b29
  have b344 : ¬ v 344 := u3x0 h.g52.c7121 (neg2 b244) b29
  have b38 : ¬ v 38 := u8x2 (d9908 v h) (neg2 b37) (neg2 b46) b204 (neg2 b26) b240 b132 (neg2 b34)
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b343 : ¬ v 343 := u3x0 h.g52.c7114 (neg2 b212) b30
  have b371 : ¬ v 371 := u3x0 h.g54.c7346 (neg2 b212) b30
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d9917 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u10x0 (d9901 v h) b50 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b3 : v 3 := u19x0 (d9902 v h) b204 b306 b342 b370 b20 b225 b230 (neg2 b26) b240 b163 b49 b7 b273 (neg2 b17) (neg2 b34) (neg2 b127) b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b43 : v 43 := u10x0 (d9903 v h) b6 b204 b4 b230 b240 b132 b273 (neg2 b127) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b153 : v 153 := u14x0 (d9909 v h) (neg2 b3) b204 (neg2 b36) b50 (neg2 b168) b240 b163 b49 b132 b18 b235 b199 (neg2 b1)
  have b107 : ¬ v 107 := u8x0 (d9911 v h) b11 b9 b123 b6 b19 (neg2 b127) b2
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b57 : ¬ v 57 := u11x0 (d9912 v h) (neg2 b105) (neg2 b25) (neg2 b3) b155 (neg2 b26) b50 (neg2 b168) b49 (neg2 b127) (neg2 b1)
  have b327 : ¬ v 327 := u3x0 h.g50.c6977 (neg2 b153) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7441 (neg2 b153) b57
  have b355 : ¬ v 355 := u3x0 h.g53.c7209 (neg2 b153) b57
  have b275 : ¬ v 275 := u18x0 (d9914 v h) b57 (neg2 b153) b11 b9 b361 b333 b305 (neg2 b3) (neg2 b36) b50 (neg2 b168) b163 b49 b18 b235 b199 b2
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b46 : v 46 := u9x0 (d9915 v h) (neg2 b212) (neg2 b25) (neg2 b3) b204 b230 b240 b132 b122
  have b37 : ¬ v 37 := u19x0 (d9916 v h) (neg2 b46) (neg2 b212) (neg2 b244) b11 b369 b341 (neg2 b25) b204 b342 b370 (neg2 b26) b240 b163 b7 (neg2 b17) (neg2 b34) b235 b199
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b45 : v 45 := u5x2 h.g40.c5170 b9 b37 b189 b225
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b22 : ¬ v 22 := u4x1 h.g5.c443 (neg2 b21) (neg2 b45) (neg2 b46)
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g9.c858 b2 b9 b11 b71 b72

theorem d9918 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 3 ∨ ¬ v 276 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 306 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 20 ∨ ¬ v 26 ∨ v 163 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9919 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 276 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 367 ∨ v 339 ∨ v 306 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 20 ∨ v 230 ∨ ¬ v 26 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b25 : v 25 := u18x0 (d9918 v h) b3 (neg2 b276) b315 b343 b371 b306 b342 b314 b370 b20 (neg2 b26) b163 b7 b18 b235 b199 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b29 : ¬ v 29 := u13x0 (d9893 v h) (neg2 b25) b43 (neg2 b41) (neg2 b244) b367 b339 b365 b337 (neg2 b17) b338 b366 b74
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  exact u12x12 (d9878 v h) b29 b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7

theorem d9920 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ ¬ v 3 ∨ ¬ v 244 ∨ v 315 ∨ v 343 ∨ v 371 ∨ v 342 ∨ v 314 ∨ v 370 ∨ v 20 ∨ ¬ v 26 ∨ ¬ v 8 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b371 : ¬ v 371 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b41 : v 41 := u4x3 (d8044 v h) b240 b25 b49
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b30 : v 30 := u18x0 (d9153 v h) b44 b306 b342 b314 b370 b315 b343 b371 b20 (neg2 b70) b305 (neg2 b17) (neg2 b41) b25 b240 b7 (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  have b22 : ¬ v 22 := u4x1 h.g4.c387 (neg2 b21) (neg2 b29) (neg2 b30)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9921 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b230 : ¬ v 230 := u9x0 (d8432 v h) b379 b295 b351 b90 b50 b352 b296 b380
  have b20 : ¬ v 20 := u10x0 (d9901 v h) b50 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b204 : v 204 := u10x0 (d9917 v h) b50 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b3 : v 3 := u20x0 (d9919 v h) (neg2 b276) b315 b343 b371 b367 b339 b306 b342 b314 b370 b20 b230 (neg2 b26) b49 b7 b18 b235 b199 (neg2 b1)
  have b25 : v 25 := u19x0 (d9920 v h) (neg2 b3) (neg2 b244) b315 b343 b371 b342 b314 b370 b20 (neg2 b26) (neg2 b8) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d9922 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 230 ∨ ¬ v 20 ∨ v 3 ∨ v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b6 : v 6 := u5x0 h.g37.c4769 b35 b43 b51 b230
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b244 : ¬ v 244 := u18x8 (d9900 v h) (neg2 b27) b306 b342 b314 b370 b315 b343 b371 (neg2 b20) (neg2 b26) (neg2 b8) b163 b7 b18 b235 b199 (neg2 b1)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b276 : ¬ v 276 := u2x0 h.g46.c6553 b244
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b57 : v 57 := u8x0 (d9896 v h) (neg2 b36) b328 b326 (neg2 b189) (neg2 b168) (neg2 b34) (neg2 b158)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d9923 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 52 ∨ ¬ v 189 ∨ v 328 ∨ v 326 ∨ ¬ v 50 ∨ ¬ v 168 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  exact u4x4 h.g9.c765 (neg2 b50) (neg2 b52) (neg2 b58) (neg2 b60)

theorem d9924 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 36 ∨ ¬ v 41 ∨ ¬ v 20 ∨ v 3 ∨ v 204 ∨ ¬ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b57 : v 57 := u8x0 (d9923 v h) (neg2 b52) (neg2 b189) b328 b326 (neg2 b50) (neg2 b168) (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b60 : ¬ v 60 := u4x3 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b57)
  have b61 : ¬ v 61 := u4x3 h.g8.c732 (neg2 b41) (neg2 b45) (neg2 b57)
  have b382 : ¬ v 382 := u3x0 h.g55.c7435 (neg2 b127) b59
  have b354 : ¬ v 354 := u3x0 h.g53.c7203 (neg2 b127) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b247 : ¬ v 247 := u2x0 h.g32.c4062 b96
  have b246 : ¬ v 246 := u2x0 h.g32.c4054 b95
  exact u4x4 h.g32.c4070 (neg2 b248) b245 b246 b247

theorem d9925 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 53 ∨ v 29 ∨ v 51 ∨ v 11 ∨ v 25 ∨ ¬ v 26 ∨ ¬ v 50 ∨ v 74 ∨ v 66 := by
  apply Classical.byContradiction
  intro rejected
  have b210 : v 210 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : v 91 := u2x1 h.g29.c3822 (neg2 b210)
  have b67 : ¬ v 67 := u3x1 h.g29.c3823 (neg2 b210) b11
  have b56 : v 56 := u5x4 h.g19.c2633 b51 b53 b74 (neg2 b91)
  have b32 : v 32 := u5x4 h.g13.c1574 b25 b29 b66 b67
  exact u4x4 h.g6.c573 (neg2 b26) (neg2 b32) (neg2 b50) (neg2 b56)

theorem d9926 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 20 ∨ v 3 ∨ v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b209 : ¬ v 209 := u2x0 h.g29.c3814 b89
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b36 : ¬ v 36 := u13x0 (d9922 v h) b230 (neg2 b20) b3 b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u14x0 (d9924 v h) b36 (neg2 b41) (neg2 b20) b3 b204 (neg2 b50) (neg2 b168) b240 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b52 : v 52 := u5x1 (d9870 v h) b53 (neg2 b244) (neg2 b168) b49
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b58 : ¬ v 58 := u4x2 h.g9.c765 (neg2 b50) (neg2 b52) (neg2 b60)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b241 : ¬ v 241 := u2x0 h.g32.c4021 b94
  have b210 : ¬ v 210 := u10x0 (d9925 v h) b53 b29 b51 b11 b25 (neg2 b26) (neg2 b50) b74 b66
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  have b92 : v 92 := u2x1 h.g30.c3830 (neg2 b211)
  have b75 : v 75 := u5x3 h.g19.c2629 b51 b53 b74 (neg2 b92)
  have b243 : ¬ v 243 := u3x0 h.g32.c4044 (neg2 b92) b53
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  exact u4x4 h.g32.c4045 (neg2 b244) b241 b242 b243

theorem d9927 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 275 ∨ ¬ v 230 ∨ ¬ v 20 ∨ v 3 ∨ v 204 ∨ ¬ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b41 : ¬ v 41 := u14x2 (d9924 v h) (neg2 b275) b36 (neg2 b20) b3 b204 (neg2 b50) (neg2 b168) b240 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b225 : ¬ v 225 := u5x4 h.g33.c4141 b3 b122 b41 b194
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b4 : ¬ v 4 := u4x0 h.g3.c317 (neg2 b8) (neg2 b50) (neg2 b52)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d9928 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 3 ∨ v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b230 : v 230 := u12x0 (d9926 v h) (neg2 b20) b3 b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b36 : v 36 := u14x0 (d9927 v h) (neg2 b275) (neg2 b230) (neg2 b20) b3 b204 (neg2 b50) (neg2 b168) b240 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b21 : ¬ v 21 := u4x3 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b20)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d9929 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b20 : ¬ v 20 := u11x0 (d9928 v h) b3 b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b324 : ¬ v 324 := u3x0 h.g50.c6955 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b225 : ¬ v 225 := u5x3 (d8326 v h) b49 b352 b380 b324
  have b230 : v 230 := u19x7 (d9902 v h) b3 b204 b306 b342 b370 b20 b225 (neg2 b26) b240 b163 b49 b7 b273 (neg2 b17) (neg2 b34) (neg2 b127) b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b9 : v 9 := u5x0 h.g39.c5155 b37 b153 (neg2 b208) b225
  exact u4x4 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17) (neg2 b21)

theorem d9930 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 9 ∨ v 11 ∨ ¬ v 25 ∨ v 230 ∨ v 361 ∨ v 333 ∨ v 305 ∨ ¬ v 3 ∨ v 204 ∨ ¬ v 50 ∨ ¬ v 168 ∨ v 240 ∨ v 163 ∨ v 49 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b29 : ¬ v 29 := u4x1 h.g6.c570 (neg2 b26) (neg2 b50) (neg2 b53)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b46 : v 46 := u9x0 (d9915 v h) (neg2 b212) (neg2 b25) (neg2 b3) b204 b230 b240 b132 b122
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b22 : ¬ v 22 := u4x1 h.g5.c443 (neg2 b21) (neg2 b45) (neg2 b46)
  have b38 : v 38 := u5x1 h.g42.c5639 b22 b163 b199 b235
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u5x5 h.g9.c858 b2 b9 b11 b71 b72

theorem d9932 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 37 ∨ ¬ v 248 ∨ ¬ v 36 ∨ v 204 ∨ ¬ v 50 ∨ ¬ v 8 ∨ v 240 ∨ v 132 ∨ ¬ v 34 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b54 : ¬ v 54 := u4x3 h.g7.c655 (neg2 b34) (neg2 b38) (neg2 b50)
  have b12 : ¬ v 12 := u4x1 h.g3.c272 (neg2 b8) (neg2 b36) (neg2 b38)
  have b46 : ¬ v 46 := u8x1 (d9908 v h) (neg2 b37) (neg2 b38) b204 (neg2 b26) b240 b132 (neg2 b34)
  exact u5x5 h.g41.c5529 b12 b122 b46 b54 (neg2 b248)

theorem d9933 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 248 ∨ ¬ v 208 ∨ v 369 ∨ v 341 ∨ v 11 ∨ ¬ v 25 ∨ v 342 ∨ v 370 ∨ ¬ v 36 ∨ v 204 ∨ ¬ v 50 ∨ ¬ v 8 ∨ v 240 ∨ v 163 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  have b38 : ¬ v 38 := u11x0 (d9932 v h) (neg2 b37) (neg2 b248) (neg2 b36) b204 (neg2 b50) (neg2 b8) b240 b132 (neg2 b34) b122
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b372 : ¬ v 372 := u3x0 h.g54.c7354 (neg2 b248) b30
  have b344 : ¬ v 344 := u3x0 h.g52.c7122 (neg2 b248) b30
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d9934 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 335 ∨ v 363 ∨ ¬ v 248 ∨ v 11 ∨ v 362 ∨ v 334 ∨ v 361 ∨ v 333 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inl z))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d9935 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 3 ∨ ¬ v 8 ∨ v 163 ∨ ¬ v 17 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9936 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : v 3 := u10x0 (d9929 v h) b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b43 : v 43 := u10x0 (d9903 v h) b6 b204 b4 b230 b240 b132 b273 (neg2 b127) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b276 : ¬ v 276 := u20x0 (d9930 v h) b9 b11 (neg2 b25) b230 b361 b333 b305 (neg2 b3) b204 (neg2 b50) (neg2 b168) b240 b163 b49 b132 b18 b235 b199 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b37 : ¬ v 37 := u20x0 (d9933 v h) (neg2 b248) (neg2 b208) b369 b341 b11 (neg2 b25) b342 b370 (neg2 b36) b204 (neg2 b50) (neg2 b8) b240 b163 b7 b18 b235 b199 b122
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  exact u10x10 (d9934 v h) b12 b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2

theorem d9937 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b3 : v 3 := u10x0 (d9929 v h) b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b230 : v 230 := u10x0 (d9936 v h) b204 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d9938 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u9x0 (d9937 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4922 b7 b36 (neg2 b168) (neg2 b204)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b58 : ¬ v 58 := u4x2 h.g9.c765 (neg2 b50) (neg2 b52) (neg2 b60)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  exact u7x7 (d9308 v h) (neg2 b204) b25 b36 b28 b153 b7 (neg2 b168)

theorem d9939 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u9x0 (d9937 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b36 : v 36 := u10x0 (d9938 v h) b3 (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b26 : ¬ v 26 := u11x0 (d9886 v h) (neg2 b53) (neg2 b36) (neg2 b168) (neg2 b244) (neg2 b204) (neg2 b50) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b194 : ¬ v 194 := u5x3 h.g36.c4540 b26 b132 (neg2 b158) b240
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b10 : v 10 := u5x0 h.g40.c5251 b37 b45 b194 b230
  have b51 : ¬ v 51 := u4x2 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b53)
  have b27 : ¬ v 27 := u13x0 (d9887 v h) (neg2 b271) b370 b314 b342 b37 (neg2 b8) (neg2 b244) (neg2 b204) (neg2 b6) b7 (neg2 b5) (neg2 b1)
  exact u5x5 h.g38.c4823 b27 (neg2 b127) b43 b51 b240

theorem d9940 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b50 : v 50 := u9x0 (d9921 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u9x0 (d9937 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b3 : v 3 := u9x0 (d9939 v h) (neg2 b168) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b53 : v 53 := u5x0 (d9870 v h) b52 (neg2 b244) (neg2 b168) b49
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b26 : ¬ v 26 := u11x0 (d9886 v h) (neg2 b53) (neg2 b36) (neg2 b168) (neg2 b244) (neg2 b204) (neg2 b50) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b194 : ¬ v 194 := u5x3 h.g36.c4540 b26 b132 (neg2 b158) b240
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b25 : v 25 := u4x1 (d8044 v h) b240 b49 b41
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u12x12 (d9878 v h) b29 b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7

theorem d9941 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 8 ∨ v 57 ∨ v 308 ∨ ¬ v 60 ∨ v 3 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  exact u4x4 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58) (neg2 b60)

theorem d9942 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 37 ∨ v 349 ∨ v 377 ∨ v 348 ∨ v 376 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 132 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b29 : v 29 := u5x0 h.g41.c5347 b132 b168 b53 b240
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b10 : v 10 := u5x0 h.g40.c5203 b122 b45 b53 b230
  have b350 : ¬ v 350 := u3x0 h.g52.c7171 (neg2 b244) b45
  have b378 : ¬ v 378 := u3x0 h.g55.c7403 (neg2 b244) b45
  have b4 : ¬ v 4 := u4x0 h.g3.c262 (neg2 b10) (neg2 b34) (neg2 b37)
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d9943 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 348 ∨ v 376 ∨ v 3 ∨ v 230 ∨ ¬ v 244 ∨ v 9 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b20 : v 20 := u5x0 h.g39.c5070 b36 b163 b199 b235
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b8 : v 8 := u5x0 h.g38.c4956 b122 b44 (neg2 b204) b230
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b189 : ¬ v 189 := u7x0 (d9941 v h) (neg2 b8) b57 b308 (neg2 b60) b3 (neg2 b158)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b53 : v 53 := u15x0 (d9942 v h) (neg2 b37) b349 b377 b348 b376 (neg2 b41) b230 (neg2 b244) (neg2 b25) b168 b240 b132 (neg2 b34) b2
  have b50 : ¬ v 50 := u4x2 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b53)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  exact u6x6 (d9029 v h) (neg2 b158) b90 b381 b353 b49 b50

theorem d9944 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 44 ∨ ¬ v 50 ∨ v 348 ∨ v 376 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 132 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b53 : v 53 := u15x0 (d9942 v h) (neg2 b37) b349 b377 b348 b376 (neg2 b41) b230 (neg2 b244) (neg2 b25) b168 b240 b132 (neg2 b34) b2
  exact u4x4 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50) (neg2 b53)

theorem d9945 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 306 ∨ ¬ v 8 ∨ ¬ v 50 ∨ v 348 ∨ v 376 ∨ ¬ v 41 ∨ v 3 ∨ v 230 ∨ ¬ v 244 ∨ v 9 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b37 : ¬ v 37 := u14x0 (d9944 v h) b44 (neg2 b50) b348 b376 (neg2 b41) b230 (neg2 b244) (neg2 b25) b168 b240 b132 (neg2 b34) b2
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b10 : ¬ v 10 := u4x1 h.g2.c215 (neg2 b8) (neg2 b20) (neg2 b21)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d9946 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 41 ∨ ¬ v 276 ∨ ¬ v 51 ∨ ¬ v 25 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  exact u5x5 h.g42.c5691 b30 b132 b46 b54 (neg2 b248)

theorem d9947 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 50 ∨ ¬ v 36 ∨ v 348 ∨ v 376 ∨ ¬ v 41 ∨ v 3 ∨ v 230 ∨ ¬ v 244 ∨ v 9 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b8 : v 8 := u5x0 h.g38.c4956 b122 b44 (neg2 b204) b230
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : v 306 := u20x1 (d9945 v h) (neg2 b20) (neg2 b8) (neg2 b50) b348 b376 (neg2 b41) b3 b230 (neg2 b244) b9 (neg2 b25) b168 b240 b163 b132 b18 b235 b199 b2
  exact u3x3 h.g48.c6804 (neg2 b306) (neg2 b158) b4

theorem d9948 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 308 ∨ ¬ v 36 ∨ v 43 ∨ ¬ v 41 ∨ v 3 ∨ v 230 ∨ ¬ v 244 ∨ v 9 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 132 ∨ v 365 ∨ v 337 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b20 : ¬ v 20 := u19x0 (d9947 v h) (neg2 b50) (neg2 b36) b348 b376 (neg2 b41) b3 b230 (neg2 b244) b9 (neg2 b25) b168 b240 b163 b132 b18 b235 b199 b2
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b29 : ¬ v 29 := u13x0 (d9893 v h) (neg2 b25) b43 (neg2 b41) (neg2 b244) b367 b339 b365 b337 (neg2 b17) b338 b366 b74
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b30 : v 30 := u5x0 h.g42.c5672 b132 b168 b54 b240
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d9949 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 25 ∨ v 163 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9950 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u8x0 (d9940 v h) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b9 : ¬ v 9 := u7x0 (d9892 v h) (neg2 b25) b168 b240 b132 (neg2 b5) (neg2 b1)
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b36 : v 36 := u16x0 (d9943 v h) b348 b376 b3 b230 (neg2 b244) b9 b168 b240 b163 b49 b7 b18 b235 b199 b2
  have b248 : ¬ v 248 := u8x0 (d9946 v h) (neg2 b41) (neg2 b276) (neg2 b51) (neg2 b25) b132 (neg2 b5) (neg2 b1)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b50 : ¬ v 50 := u20x0 (d9948 v h) b308 (neg2 b36) b43 (neg2 b41) b3 b230 (neg2 b244) b9 (neg2 b25) b168 b240 b163 b132 b365 b337 b18 b235 b199 b2
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b29 : ¬ v 29 := u8x0 (d9889 v h) (neg2 b26) (neg2 b25) (neg2 b41) (neg2 b17) (neg2 b34) b235 b199
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  have b372 : ¬ v 372 := u3x0 h.g54.c7353 (neg2 b244) b29
  have b344 : ¬ v 344 := u3x0 h.g52.c7121 (neg2 b244) b29
  have b30 : ¬ v 30 := u8x0 (d9949 v h) (neg2 b26) (neg2 b25) b163 (neg2 b17) (neg2 b34) b235 b199
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b212 : ¬ v 212 := u5x3 h.g42.c5669 b30 b132 b168 b240
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u4x1 h.g41.c5422 b140 b212 b248
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b370 : ¬ v 370 := u3x0 h.g54.c7338 (neg2 b176) b30
  have b342 : ¬ v 342 := u3x0 h.g52.c7106 (neg2 b176) b30
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b10 : ¬ v 10 := u4x0 h.g4.c331 (neg2 b12) (neg2 b53) (neg2 b54)
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u5x5 h.g12.c1255 b8 b10 (neg2 b70) b79 b80

theorem d9951 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 307 ∨ v 305 ∨ ¬ v 3 ∨ ¬ v 276 ∨ ¬ v 51 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b30 : ¬ v 30 := u8x0 (d9949 v h) (neg2 b26) (neg2 b25) b163 (neg2 b17) (neg2 b34) b235 b199
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d9952 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 3 ∨ v 163 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b22 : ¬ v 22 := u4x3 h.g2.c201 (neg2 b3) (neg2 b12) (neg2 b17)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d9953 (v : Nat → Prop) (h : Inputs v) : v 307 ∨ ¬ v 3 ∨ ¬ v 276 ∨ ¬ v 25 ∨ v 168 ∨ v 240 ∨ v 163 ∨ v 132 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : ¬ v 307 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b306 : ¬ v 306 := u7x0 (d9952 v h) (neg2 b3) b163 b18 b235 b199 (neg2 b262)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b51 : v 51 := u5x3 h.g37.c4778 b27 b132 b168 b240
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : ¬ v 26 := u15x0 (d9951 v h) b307 b305 (neg2 b3) (neg2 b276) (neg2 b51) (neg2 b25) b168 b240 b163 b132 b18 b235 b199 b2
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b194 : ¬ v 194 := u5x3 h.g35.c4531 b26 b132 b168 b240
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  exact u7x7 (d9904 v h) (neg2 b11) (neg2 b248) b194 (neg2 b43) (neg2 b3) (neg2 b5) (neg2 b1)

theorem d9954 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b168 : ¬ v 168 := u8x0 (d9940 v h) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b25 : v 25 := u4x2 (d8026 v h) b168 b240 b49
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b3 : v 3 := u8x0 (d9950 v h) b240 b49 b7 b18 b235 b199 (neg2 b1)
  have b307 : v 307 := u12x0 (d9953 v h) (neg2 b3) (neg2 b276) (neg2 b25) b168 b240 b163 b132 b18 b235 b199 (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b26 : ¬ v 26 := u8x1 (d9949 v h) (neg2 b30) (neg2 b25) b163 (neg2 b17) (neg2 b34) b235 b199
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b194 : ¬ v 194 := u5x3 h.g35.c4531 b26 b132 b168 b240
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x2 h.g6.c555 (neg2 b29) (neg2 b30) (neg2 b46)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d9955 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 25 ∨ ¬ v 52 ∨ ¬ v 26 ∨ ¬ v 168 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x1 h.g7.c653 (neg2 b34) (neg2 b50) (neg2 b52)
  have b28 : ¬ v 28 := u4x1 h.g6.c569 (neg2 b26) (neg2 b50) (neg2 b52)
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  exact u10x10 (d9178 v h) b28 b371 b343 b315 b344 b372 b316 b36 (neg2 b168) b25

theorem d9956 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 26 ∨ ¬ v 168 ∨ v 204 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b36 : ¬ v 36 := u4x3 h.g6.c513 (neg2 b26) (neg2 b28) (neg2 b34)
  have b27 : ¬ v 27 := u4x2 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b28)
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b59 : v 59 := u5x4 h.g37.c4819 b27 (neg2 b127) b43 b204
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  exact u9x9 (d9087 v h) b60 (neg2 b168) b382 b354 b326 b93 b356 b328 b384

theorem d9957 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 28 ∨ v 9 ∨ v 153 ∨ ¬ v 26 ∨ ¬ v 168 ∨ ¬ v 208 ∨ ¬ v 240 ∨ v 49 ∨ v 7 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b50 : ¬ v 50 := u8x0 (d9955 v h) b25 (neg2 b52) (neg2 b26) (neg2 b168) (neg2 b240) b7 (neg2 b34)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b225 : ¬ v 225 := u5x3 (d8196 v h) b49 b352 b380 b90
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9958 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b240 : v 240 := u7x0 (d9954 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b6 : v 6 := u5x0 h.g37.c4736 (neg2 b127) b43 b194 b230
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b28 : ¬ v 28 := u11x0 (d9956 v h) (neg2 b6) b43 (neg2 b26) (neg2 b168) b204 (neg2 b240) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b25 : v 25 := u12x0 (d9957 v h) b28 b9 b153 (neg2 b26) (neg2 b168) (neg2 b208) (neg2 b240) b49 b7 (neg2 b34) b2
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b29 : ¬ v 29 := u8x0 (d9889 v h) (neg2 b26) (neg2 b25) (neg2 b41) (neg2 b17) (neg2 b34) b235 b199
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6881 (neg2 b208) b29
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d9959 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 230 ∨ v 49 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  exact u5x5 (d9733 v h) b50 (neg2 b230) b49 b296 (neg2 b158)

theorem d9960 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 26 ∨ ¬ v 168 ∨ ¬ v 240 ∨ v 7 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u4x1 h.g7.c653 (neg2 b34) (neg2 b50) (neg2 b52)
  have b25 : v 25 := u8x1 (d9955 v h) (neg2 b50) (neg2 b52) (neg2 b26) (neg2 b168) (neg2 b240) b7 (neg2 b34)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b189 : v 189 := u5x3 h.g38.c4918 b7 b36 (neg2 b168) (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  exact u8x8 (d7796 v h) b33 b375 b347 b319 (neg2 b189) b373 b345 b317

theorem d9961 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 3 ∨ v 230 ∨ ¬ v 208 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  exact u5x5 h.g40.c5200 b10 b122 b45 (neg2 b208) b230

theorem d9962 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b163 : ¬ v 163 := u7x0 (d9895 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b240 : v 240 := u7x0 (d9954 v h) b49 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b50 : ¬ v 50 := u7x0 (d9960 v h) (neg2 b52) (neg2 b26) (neg2 b168) (neg2 b240) b7 (neg2 b34)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b3 : v 3 := u8x1 (d9958 v h) b230 b49 b7 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b43 : v 43 := u5x2 h.g37.c4736 b6 (neg2 b127) b194 b230
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b327 : ¬ v 327 := u2x0 h.g50.c6976 b176
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b9 : ¬ v 9 := u7x0 (d9961 v h) (neg2 b43) (neg2 b3) b230 (neg2 b208) (neg2 b5) (neg2 b1)
  have b107 : ¬ v 107 := u8x0 (d9911 v h) b11 b9 b123 b6 b19 (neg2 b127) b2
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b67 : ¬ v 67 := u3x1 h.g22.c3177 (neg2 b111) b7
  have b75 : ¬ v 75 := u3x1 h.g22.c3179 (neg2 b111) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b239 : v 239 := u5x4 h.g32.c4020 (neg2 b240) b236 b237 b238
  have b76 : ¬ v 76 := u3x1 h.g32.c4015 (neg2 b239) b20
  have b68 : ¬ v 68 := u3x1 h.g32.c4013 (neg2 b239) b7
  have b10 : v 10 := u5x1 h.g11.c1183 b6 b12 b75 b76
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d9963 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 50 ∨ v 204 ∨ v 25 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b275 : ¬ v 275 := u14x0 (d9924 v h) b36 (neg2 b41) (neg2 b20) b3 b204 (neg2 b50) (neg2 b168) b240 b7 (neg2 b17) (neg2 b34) (neg2 b127) (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b225 : v 225 := u5x4 h.g38.c4923 b7 b36 (neg2 b168) b52
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u8x4 (d7796 v h) b33 b375 b347 b319 b373 b345 b317
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b210 : ¬ v 210 := u10x0 (d9925 v h) b53 b29 b51 b11 b25 (neg2 b26) (neg2 b50) b74 b66
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  exact u2x2 h.g30.c3830 (neg2 b211) b92

theorem d9964 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 380 ∨ ¬ v 50 ∨ v 9 ∨ v 11 ∨ v 306 ∨ ¬ v 26 ∨ v 25 ∨ v 3 ∨ v 379 ∨ v 51 ∨ ¬ v 34 ∨ v 74 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b210 : ¬ v 210 := u10x0 (d9925 v h) b53 b29 b51 b11 b25 (neg2 b26) (neg2 b50) b74 b66
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b211 : v 211 := u4x3 h.g30.c3838 (neg2 b212) b209 b210
  exact u2x2 h.g30.c3830 (neg2 b211) b92

theorem d9965 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 6 ∨ v 204 ∨ v 25 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b36 : v 36 := u12x0 (d9963 v h) (neg2 b50) b204 b25 b3 (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b276 : ¬ v 276 := u14x0 (d9964 v h) b380 (neg2 b50) b9 b11 b306 (neg2 b26) b25 b3 b379 b51 (neg2 b34) b74 b2
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b38 : ¬ v 38 := u11x0 (d9932 v h) (neg2 b37) (neg2 b248) (neg2 b36) b204 (neg2 b50) (neg2 b8) b240 b132 (neg2 b34) b122
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b54 : v 54 := u5x3 h.g41.c5484 b11 b38 b153 (neg2 b248)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b46 : ¬ v 46 := u4x1 h.g8.c705 (neg2 b41) (neg2 b49) (neg2 b54)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d9966 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 352 ∨ v 380 ∨ v 9 ∨ v 11 ∨ ¬ v 41 ∨ v 204 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 379 ∨ v 351 ∨ ¬ v 49 ∨ v 7 ∨ v 273 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b225 : v 225 := u5x4 h.g38.c4923 b7 b36 (neg2 b168) b52
  have b60 : v 60 := u5x4 h.g38.c4925 b7 b36 (neg2 b168) b52
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u7x0 (d9941 v h) (neg2 b8) b57 b308 (neg2 b60) b3 (neg2 b158)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d9967 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 352 ∨ v 380 ∨ v 9 ∨ v 11 ∨ v 306 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 204 ∨ v 153 ∨ v 3 ∨ v 240 ∨ v 379 ∨ v 351 ∨ ¬ v 49 ∨ v 132 ∨ ¬ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b352 : ¬ v 352 := fun z => rejected (Or.inr (Or.inl z))
  have b380 : ¬ v 380 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b209 : ¬ v 209 := u2x0 (d7956 v h) b11
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b53 : ¬ v 53 := u4x3 h.g8.c704 (neg2 b41) (neg2 b45) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b211 : ¬ v 211 := u2x0 h.g30.c3830 b92
  have b210 : ¬ v 210 := u2x0 h.g29.c3822 b91
  exact u4x4 h.g30.c3838 (neg2 b212) b209 b210 b211

theorem d9968 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 25 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b41 : v 41 := u4x2 (d8038 v h) b204 b25 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9846 v h) (neg2 b27) b204 b240 (neg2 b41) b132 (neg2 b5) (neg2 b1)
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b50 : ¬ v 50 := u12x0 (d9965 v h) (neg2 b6) b204 b25 b3 (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b36 : v 36 := u20x0 (d9966 v h) b352 b380 b9 b11 (neg2 b41) b204 b3 (neg2 b168) b240 b379 b351 (neg2 b49) b7 b273 (neg2 b17) (neg2 b34) b235 b199 b2
  have b276 : ¬ v 276 := u18x0 (d9967 v h) b352 b380 b9 b11 b306 (neg2 b41) (neg2 b26) b204 b153 b3 b240 b379 b351 (neg2 b49) b132 (neg2 b34) (neg2 b70)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b328 : ¬ v 328 := u2x0 h.g50.c6984 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u10x0 (d9875 v h) b11 b9 (neg2 b26) b204 b240 b225 b153 b132 (neg2 b34)
  have b20 : ¬ v 20 := u17x6 (d9897 v h) (neg2 b36) b155 b328 (neg2 b208) b204 (neg2 b41) b225 b50 (neg2 b168) b240 b132 (neg2 b17) (neg2 b34) (neg2 b127) b18 (neg2 b1)
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7341 (neg2 b189) b25
  have b30 : v 30 := u11x1 (d9149 v h) (neg2 b248) b342 b370 b343 b371 b20 (neg2 b17) b25 b7 (neg2 b1)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27) (neg2 b30)

theorem d9969 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 244 ∨ ¬ v 204 ∨ v 25 ∨ v 230 ∨ v 153 ∨ ¬ v 168 ∨ v 240 ∨ v 51 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b36 : v 36 := u7x2 (d9308 v h) (neg2 b204) b25 b28 b153 b7 (neg2 b168)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b53 : ¬ v 53 := u11x1 (d9886 v h) (neg2 b26) (neg2 b36) (neg2 b168) (neg2 b244) (neg2 b204) (neg2 b50) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  exact u5x5 h.g40.c5159 b9 b37 b153 b53 (neg2 b244)

theorem d9970 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 33 ∨ ¬ v 50 ∨ ¬ v 244 ∨ ¬ v 204 ∨ v 25 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 51 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b43 : v 43 := u15x0 (d9969 v h) (neg2 b26) (neg2 b50) (neg2 b244) (neg2 b204) b25 b230 b153 (neg2 b168) b240 b51 b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b36 : v 36 := u6x0 (d9120 v h) b33 b189 (neg2 b204) (neg2 b168) b7
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b53 : ¬ v 53 := u11x1 (d9886 v h) (neg2 b26) (neg2 b36) (neg2 b168) (neg2 b244) (neg2 b204) (neg2 b50) b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b380 : ¬ v 380 := u3x0 h.g55.c7419 (neg2 b168) b52
  have b352 : ¬ v 352 := u3x0 h.g53.c7187 (neg2 b168) b52
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  have b92 : ¬ v 92 := u4x0 h.g55.c7431 b379 b380 b381
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b193 : ¬ v 193 := u2x0 h.g28.c3714 b92
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  exact u5x5 h.g28.c3722 (neg2 b194) b190 b191 b192 b193

theorem d9971 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 244 ∨ ¬ v 204 ∨ v 25 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 272 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b26 : ¬ v 26 := u15x0 (d9970 v h) b33 (neg2 b50) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b51 b7 (neg2 b34) (neg2 b127) (neg2 b1)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b194 : ¬ v 194 := u5x3 h.g36.c4540 b26 b132 (neg2 b158) b240
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b44 : v 44 := u8x2 (d9229 v h) b78 b114 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b36 : v 36 := u6x0 (d9120 v h) b33 b189 (neg2 b204) (neg2 b168) b7
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b37 : v 37 := u13x5 (d9887 v h) (neg2 b27) (neg2 b271) b370 b314 b342 (neg2 b8) (neg2 b244) (neg2 b204) (neg2 b6) b7 (neg2 b5) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d9972 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 26 ∨ ¬ v 244 ∨ ¬ v 204 ∨ v 25 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 51 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 127 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b27 : v 27 := u5x0 h.g38.c4823 (neg2 b127) b43 b51 b240
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b189 : v 189 := u5x3 h.g39.c5153 b9 b37 b153 (neg2 b244)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  exact u3x3 h.g48.c6811 (neg2 b307) (neg2 b189) b3

theorem d9973 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 194 ∨ ¬ v 26 ∨ ¬ v 204 ∨ v 25 ∨ v 153 ∨ ¬ v 168 ∨ v 7 ∨ ¬ v 17 ∨ v 235 ∨ v 199 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b60 : v 60 := u5x4 h.g38.c4922 b7 b36 (neg2 b168) (neg2 b204)
  have b28 : v 28 := u7x3 (d9308 v h) (neg2 b204) b25 b36 b153 b7 (neg2 b168)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g7.c597 (neg2 b26) (neg2 b28) (neg2 b60)
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d9974 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u11x0 (d9968 v h) b25 b230 b3 (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b50 : ¬ v 50 := u14x0 (d9971 v h) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 (neg2 b49) b7 (neg2 b34) (neg2 b127) b272 (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4543 b132 (neg2 b158) b50 b240
  have b43 : v 43 := u14x0 (d9972 v h) (neg2 b26) (neg2 b244) (neg2 b204) b25 b230 b3 (neg2 b168) b240 b51 b7 (neg2 b34) (neg2 b127) b2
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b36 : v 36 := u12x0 (d9973 v h) (neg2 b194) (neg2 b26) (neg2 b204) b25 b153 (neg2 b168) b7 (neg2 b17) b235 b199 (neg2 b158)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b29 : v 29 := u10x7 (d9885 v h) b25 b342 b314 b370 b315 b343 b371 (neg2 b244) b7
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b11 : v 11 := u3x2 h.g46.c6558 (neg2 b276) (neg2 b248)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u5x5 h.g41.c5529 b12 b122 b46 b54 (neg2 b248)

theorem d9975 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 189 ∨ ¬ v 194 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 8 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b163 : ¬ v 163 := u5x2 h.g37.c4787 b27 b132 b51 b240
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b30 : ¬ v 30 := u8x0 (d9949 v h) (neg2 b26) (neg2 b25) b163 (neg2 b17) (neg2 b34) b235 b199
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b176 : ¬ v 176 := u5x2 h.g42.c5675 b30 b132 b204 b240
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b37 : v 37 := u5x1 h.g39.c5153 b9 b153 b189 (neg2 b244)
  have b38 : ¬ v 38 := u8x2 (d9908 v h) (neg2 b37) (neg2 b46) b204 (neg2 b26) b240 b132 (neg2 b34)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b62 : v 62 := u5x4 h.g41.c5482 b11 b38 b153 (neg2 b212)
  have b22 : v 22 := u5x0 h.g42.c5639 b38 b163 b199 b235
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b4 : v 4 := u3x2 h.g48.c6812 (neg2 b307) (neg2 b194)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  exact u5x5 h.g38.c4910 b7 b36 b153 b189 b60

theorem d9976 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b25 : v 25 := u10x0 (d9974 v h) b230 b3 (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b313 : ¬ v 313 := u3x0 h.g49.c6863 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b43 : v 43 := u5x2 h.g37.c4796 b27 b132 b51 b240
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b204 : v 204 := u12x0 (d9975 v h) b189 (neg2 b194) (neg2 b25) b3 (neg2 b8) b240 b7 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u6x0 (d9120 v h) b33 b189 (neg2 b204) (neg2 b168) b7
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b29 : v 29 := u12x0 (d9878 v h) b315 b343 b371 b369 b341 b313 b342 b314 b370 (neg2 b244) b7
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c60 (neg2 b1) (neg2 b25) (neg2 b29)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d9977 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 230 ∨ v 3 ∨ ¬ v 8 ∨ ¬ v 168 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b20 : v 20 := u5x0 h.g39.c5079 b36 (neg2 b168) b199 b235
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d9978 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b230 : v 230 := u9x0 (d9976 v h) b3 (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b308 : ¬ v 308 := u11x0 (d9977 v h) (neg2 b230) b3 (neg2 b8) (neg2 b168) (neg2 b49) b7 (neg2 b17) (neg2 b34) b235 b199
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b339 : ¬ v 339 := u3x0 h.g51.c7081 (neg2 b212) b22
  have b367 : ¬ v 367 := u3x0 h.g54.c7313 (neg2 b212) b22
  have b283 : ¬ v 283 := u3x0 h.g47.c6616 (neg2 b212) b22
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d9979 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 89 ∨ v 369 ∨ v 341 ∨ v 11 ∨ ¬ v 25 ∨ v 342 ∨ v 370 ∨ ¬ v 26 ∨ v 204 ∨ v 176 ∨ v 163 ∨ v 52 ∨ ¬ v 168 ∨ v 240 ∨ v 379 ∨ v 351 ∨ v 323 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b176 : ¬ v 176 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b30 : ¬ v 30 := u8x0 (d9949 v h) (neg2 b26) (neg2 b25) b163 (neg2 b17) (neg2 b34) b235 b199
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b212 : v 212 := u4x2 h.g41.c5422 b140 b176 b248
  have b37 : ¬ v 37 := u19x0 (d9916 v h) (neg2 b46) (neg2 b212) (neg2 b244) b11 b369 b341 (neg2 b25) b204 b342 b370 (neg2 b26) b240 b163 b7 (neg2 b17) (neg2 b34) b235 b199
  have b21 : v 21 := u5x0 h.g40.c5314 b37 b163 b199 b235
  have b53 : ¬ v 53 := u4x3 h.g5.c452 (neg2 b17) (neg2 b21) (neg2 b49)
  have b381 : ¬ v 381 := u3x0 h.g55.c7428 (neg2 b244) b53
  have b353 : ¬ v 353 := u3x0 h.g53.c7196 (neg2 b244) b53
  exact u9x9 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353 b52

theorem d9981 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 248 ∨ ¬ v 208 ∨ v 11 ∨ v 362 ∨ v 334 ∨ v 12 ∨ v 361 ∨ v 333 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b361 : ¬ v 361 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  exact u10x10 (d9934 v h) b12 b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2

theorem d9982 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 36 ∨ v 163 ∨ ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g40.c5314 b21 b37 b163 b199 b235

theorem d9983 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 204 ∨ v 4 ∨ v 306 ∨ v 6 ∨ v 240 ∨ v 51 ∨ v 132 ∨ v 273 ∨ ¬ v 127 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b27 : v 27 := u5x0 h.g37.c4817 (neg2 b127) b43 b204 b240
  have b230 : v 230 := u5x4 h.g37.c4742 b6 (neg2 b127) b43 b51
  have b11 : ¬ v 11 := u7x0 (d9874 v h) (neg2 b27) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d9984 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : v 3 := u8x0 (d9978 v h) (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b36 : v 36 := u5x1 h.g39.c5085 b20 (neg2 b168) b52 b235
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b33 : ¬ v 33 := u4x2 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b36)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b306 : ¬ v 306 := u7x0 (d9952 v h) (neg2 b3) b163 b18 b235 b199 (neg2 b262)
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b370 : ¬ v 370 := u3x0 h.g54.c7336 (neg2 b168) b28
  have b342 : ¬ v 342 := u3x0 h.g52.c7104 (neg2 b168) b28
  have b43 : v 43 := u11x0 (d9983 v h) b204 b4 b306 b6 b240 b51 b132 b273 (neg2 b127) (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b25 : v 25 := u5x0 h.g34.c4356 b33 b41 b204 b240
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b107 : ¬ v 107 := u8x0 (d9911 v h) b11 b9 b123 b6 b19 (neg2 b127) b2
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b89 : ¬ v 89 := u3x1 h.g22.c3133 (neg2 b105) b51
  have b276 : ¬ v 276 := u24x0 (d9979 v h) b89 b369 b341 b11 (neg2 b25) b342 b370 (neg2 b26) b204 b176 b163 b52 (neg2 b168) b240 b379 b351 b323 (neg2 b49) b7 (neg2 b17) (neg2 b34) b235 b199
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b248 : ¬ v 248 := u10x1 (d9981 v h) b10 (neg2 b208) b11 b362 b334 b12 b361 b333 b2
  exact u4x4 h.g41.c5422 b140 b176 b212 b248

theorem d9985 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b309 : ¬ v 309 := u3x0 h.g49.c6830 (neg2 b127) b19
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b3 : v 3 := u8x0 (d9978 v h) (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b333 : ¬ v 333 := u3x0 h.g51.c7029 (neg2 b127) b6
  have b361 : ¬ v 361 := u3x0 h.g53.c7261 (neg2 b127) b6
  have b36 : v 36 := u5x1 h.g39.c5085 b20 (neg2 b168) b52 b235
  have b306 : ¬ v 306 := u7x0 (d9952 v h) (neg2 b3) b163 b18 b235 b199 (neg2 b262)
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b10 : ¬ v 10 := u8x0 (d9982 v h) (neg2 b36) b163 (neg2 b3) (neg2 b8) (neg2 b17) b235 b199
  have b204 : v 204 := u8x0 (d9984 v h) (neg2 b168) b240 b7 b18 b235 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b311 : ¬ v 311 := u3x0 h.g49.c6847 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u15x0 (d9130 v h) b283 b367 b311 b339 b310 b282 b338 b366 b365 b337 b309 b281 b18 b51
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b43 : v 43 := u5x2 h.g37.c4742 b6 (neg2 b127) b51 b230
  have b308 : ¬ v 308 := u3x0 h.g48.c6823 (neg2 b244) b10
  have b336 : ¬ v 336 := u3x0 h.g51.c7055 (neg2 b244) b10
  have b364 : ¬ v 364 := u3x0 h.g54.c7287 (neg2 b244) b10
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  exact u5x5 h.g9.c858 b2 b9 b11 b71 b72

theorem d9986 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 6 ∨ ¬ v 225 ∨ v 3 ∨ ¬ v 27 ∨ v 168 ∨ v 240 ∨ v 132 ∨ ¬ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b335 : ¬ v 335 := u3x0 h.g51.c7048 (neg2 b212) b12
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  exact u4x4 (d7862 v h) b72 b71 b2 b11

theorem d9987 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 78 ∨ v 370 ∨ v 342 ∨ v 344 ∨ v 372 ∨ v 36 ∨ v 369 ∨ v 341 ∨ v 77 ∨ ¬ v 204 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : ¬ v 28 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b344 : ¬ v 344 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b372 : ¬ v 372 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b369 : ¬ v 369 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u5x5 h.g16.c2005 b36 b77 b78 b79 b80

theorem d9988 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 36 ∨ v 3 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u7x0 (d9985 v h) b240 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b318 : ¬ v 318 := u3x0 h.g49.c6905 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b4 : v 4 := u10x0 (d9986 v h) (neg2 b6) (neg2 b225) b3 (neg2 b27) b168 b240 b132 (neg2 b5) b2
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b194 : ¬ v 194 := u5x3 h.g35.c4531 b26 b132 b168 b240
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b44 : v 44 := u8x2 (d9229 v h) b78 b114 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b163 : v 163 := u5x2 h.g39.c5070 b20 b36 b199 b235
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  exact u8x8 (d8378 v h) b33 b374 b346 b318 (neg2 b225) b373 b345 b317

theorem d9989 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 3 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u7x0 (d9985 v h) b240 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b6 : ¬ v 6 := u9x0 (d9988 v h) b36 b3 b240 b7 b18 b235 b199 (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4742 b6 (neg2 b127) b51 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d9990 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 225 ∨ ¬ v 26 ∨ v 153 ∨ v 189 ∨ ¬ v 27 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c515 (neg2 b26) (neg2 b30) (neg2 b34)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d9991 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 6 ∨ v 3 ∨ ¬ v 276 ∨ v 189 ∨ v 168 ∨ v 240 ∨ ¬ v 49 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b225 : ¬ v 225 := u10x2 (d9986 v h) b4 (neg2 b6) b3 (neg2 b27) b168 b240 b132 (neg2 b5) b2
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  have b212 : ¬ v 212 := u5x3 h.g42.c5669 b30 b132 b168 b240
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u2x2 h.g48.c6818 (neg2 b308) b248

theorem d9992 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 44 ∨ v 194 ∨ v 370 ∨ v 314 ∨ v 342 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 230 ∨ ¬ v 244 ∨ ¬ v 271 ∨ ¬ v 27 ∨ ¬ v 204 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b370 : ¬ v 370 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b314 : ¬ v 314 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b37 : v 37 := u13x5 (d9887 v h) (neg2 b27) (neg2 b271) b370 b314 b342 (neg2 b8) (neg2 b244) (neg2 b204) (neg2 b6) b7 (neg2 b5) (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c635 (neg2 b36) (neg2 b37) (neg2 b44)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d9993 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ v 168 ∨ v 240 ∨ ¬ v 49 ∨ v 132 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d9994 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 3 ∨ ¬ v 276 ∨ ¬ v 271 ∨ v 168 ∨ v 240 ∨ ¬ v 49 ∨ v 7 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b11 : ¬ v 11 := u7x0 (d9993 v h) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b189 : ¬ v 189 := u3x1 h.g45.c6513 (neg2 b271) b25
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : ¬ v 26 := u12x0 (d9991 v h) (neg2 b6) b3 (neg2 b276) b189 b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b34) (neg2 b1)
  have b50 : v 50 := u5x3 h.g36.c4543 b26 b132 (neg2 b158) b240
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b314 : ¬ v 314 := u3x0 h.g49.c6870 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b194 : ¬ v 194 := u5x3 h.g35.c4531 b26 b132 b168 b240
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b33 : ¬ v 33 := u4x0 h.g7.c645 (neg2 b34) (neg2 b49) (neg2 b50)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b44 : v 44 := u8x2 (d9229 v h) b78 b114 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b8 : ¬ v 8 := u16x0 (d9992 v h) (neg2 b44) b194 b370 b314 b342 (neg2 b6) (neg2 b36) b230 (neg2 b244) (neg2 b271) (neg2 b27) (neg2 b204) b7 (neg2 b5) (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  exact u5x5 h.g42.c5672 b30 b132 b168 b54 b240

theorem d9995 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 194 ∨ v 305 ∨ v 308 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  exact u5x5 h.g49.c6826 (neg2 b70) b305 b306 b307 b308

theorem d9996 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : ¬ v 168 := u7x0 (d9985 v h) b240 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d9993 v h) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b36 : v 36 := u8x0 (d9989 v h) b3 b240 b7 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u12x0 (d9994 v h) (neg2 b36) b3 (neg2 b276) (neg2 b271) b168 b240 (neg2 b49) b7 (neg2 b5) (neg2 b34) (neg2 b1)
  have b43 : v 43 := u5x2 h.g37.c4742 b6 (neg2 b127) b51 b230
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b22 : v 22 := u5x0 h.g42.c5648 b38 (neg2 b176) b199 b235
  have b54 : v 54 := u5x3 h.g42.c5672 b30 b132 b168 b240
  exact u4x4 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49) (neg2 b54)

theorem d9997 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b168 : ¬ v 168 := u7x0 (d9985 v h) b240 b7 b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b27 : v 27 := u5x0 h.g37.c4778 b132 b168 b51 b240
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b230 : ¬ v 230 := u3x1 h.g46.c6555 (neg2 b276) b2
  have b11 : ¬ v 11 := u7x0 (d9993 v h) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b248 : ¬ v 248 := u3x1 h.g46.c6558 (neg2 b276) b11
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b3 : v 3 := u7x0 (d9996 v h) b240 b7 b18 b235 b199 (neg2 b1)
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b43 : v 43 := u5x2 h.g37.c4742 b6 (neg2 b127) b51 b230
  have b306 : ¬ v 306 := u7x0 (d9952 v h) (neg2 b3) b163 b18 b235 b199 (neg2 b262)
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b12 : ¬ v 12 := u7x0 (d9935 v h) (neg2 b3) (neg2 b8) b163 (neg2 b17) b235 b199
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  exact u5x5 h.g41.c5525 b12 b122 b46 (neg2 b212) b230

theorem d9998 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 41 ∨ v 230 ∨ ¬ v 49 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u5x5 h.g41.c5528 b12 b122 b46 b54 b230

theorem d9999 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b295 : ¬ v 295 := u2x0 h.g47.c6711 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b49 : v 49 := u6x0 (d9962 v h) b7 b18 b235 b199 (neg2 b1)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b323 : ¬ v 323 := u3x0 h.g50.c6946 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b240 : v 240 := u6x0 (d9997 v h) b7 b18 b235 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b52 : v 52 := u7x0 (d9341 v h) (neg2 b240) b379 b323 b295 b351 (neg2 b168)
  have b20 : ¬ v 20 := u4x1 h.g5.c451 (neg2 b17) (neg2 b49) (neg2 b52)
  have b3 : ¬ v 3 := u4x0 h.g3.c311 (neg2 b8) (neg2 b49) (neg2 b52)
  have b50 : ¬ v 50 := u7x0 (d9960 v h) (neg2 b52) (neg2 b26) (neg2 b168) (neg2 b240) b7 (neg2 b34)
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b296 : ¬ v 296 := u3x0 h.g48.c6721 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b324 : ¬ v 324 := u3x0 h.g50.c6953 (neg2 b158) b50
  have b230 : ¬ v 230 := u10x0 (d9211 v h) b324 b352 b296 b380 b379 b351 b323 b295 b50
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b33 : ¬ v 33 := u4x0 h.g7.c647 (neg2 b36) (neg2 b49) (neg2 b52)
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b316 : ¬ v 316 := u3x0 h.g49.c6888 (neg2 b240) b28
  have b314 : ¬ v 314 := u3x0 h.g49.c6872 (neg2 b168) b28
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b44 : ¬ v 44 := u4x1 h.g8.c703 (neg2 b41) (neg2 b49) (neg2 b52)
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b6 : v 6 := u5x0 h.g37.c4742 (neg2 b127) b43 b51 b230
  have b11 : ¬ v 11 := u7x0 (d9998 v h) (neg2 b6) (neg2 b41) b230 (neg2 b49) (neg2 b5) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b313 : ¬ v 313 := u2x0 h.g49.c6860 b140
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b78 : ¬ v 78 := u5x0 h.g49.c6892 b313 b314 b315 b316
  have b25 : v 25 := u8x5 (d9229 v h) b78 b114 b44 b113 (neg2 b41) b7 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b29 : ¬ v 29 := u8x0 (d9889 v h) (neg2 b26) (neg2 b25) (neg2 b41) (neg2 b17) (neg2 b34) b235 b199
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7345 (neg2 b208) b29
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  exact u10x10 (d9089 v h) b28 (neg2 b168) b369 b341 b313 b371 b343 b315 (neg2 b240) b7

theorem d10000 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 168 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b163 : ¬ v 163 := u5x1 (d8930 v h) (neg2 b8) (neg2 b7) (neg2 b5) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b38 : ¬ v 38 := u4x3 h.g1.c104 (neg2 b7) (neg2 b11) (neg2 b36)
  exact u5x5 h.g42.c5639 b22 b38 b163 b199 b235

theorem d10001 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 11 ∨ v 305 ∨ v 4 ∨ v 273 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  exact u3x3 h.g46.c6558 (neg2 b276) (neg2 b248) b11

theorem d10002 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 11 ∨ v 305 ∨ v 4 ∨ v 273 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  exact u2x2 h.g48.c6810 (neg2 b307) b212

theorem d10003 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b36 : v 36 := u5x1 h.g39.c5079 b20 (neg2 b168) b199 b235
  have b3 : ¬ v 3 := u4x2 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b8)
  have b6 : ¬ v 6 := u4x2 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b8)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b11 : ¬ v 11 := u6x0 (d10000 v h) (neg2 b168) b18 b235 b199 (neg2 b1)
  have b194 : ¬ v 194 := u6x0 (d10001 v h) b11 b305 b4 b273 b2
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b43 : v 43 := u5x2 h.g37.c4763 b6 b35 b194 b230
  exact u4x4 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41) (neg2 b43)

theorem d10004 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 230 ∨ v 3 ∨ v 240 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b163 : v 163 := u5x2 h.g39.c5070 b20 b36 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5088 b20 b36 b199 b235
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b276 : ¬ v 276 := u12x3 (d9991 v h) (neg2 b26) (neg2 b6) b3 b189 b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b34) (neg2 b1)
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d10005 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 230 ∨ v 3 ∨ v 240 ∨ v 168 ∨ v 132 ∨ ¬ v 7 ∨ v 273 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b276 : ¬ v 276 := u12x3 (d9991 v h) (neg2 b26) (neg2 b6) b3 b189 b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b34) (neg2 b1)
  exact u4x4 (d8060 v h) b273 b275 b276 b274

theorem d10006 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 43 ∨ v 3 ∨ v 240 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b36 : v 36 := u8x0 (d10004 v h) b230 b3 b240 b18 b235 b199 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b6 : ¬ v 6 := u11x0 (d10005 v h) b230 b3 b240 b168 b132 (neg2 b7) b273 (neg2 b5) (neg2 b34) (neg2 b1)
  have b194 : v 194 := u5x3 h.g37.c4763 b6 b35 b43 b230
  have b51 : v 51 := u5x3 h.g37.c4742 b6 (neg2 b127) b43 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b25 : v 25 := u5x0 h.g34.c4344 b33 b168 b49 b240
  have b41 : v 41 := u5x2 h.g33.c4146 b3 b122 b49 b230
  have b248 : ¬ v 248 := u8x0 (d9946 v h) (neg2 b41) (neg2 b276) (neg2 b51) (neg2 b25) b132 (neg2 b5) (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b8 : v 8 := u5x0 h.g38.c4956 b122 b44 (neg2 b204) b230
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  exact u4x4 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34) (neg2 b36)

theorem d10007 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 3 ∨ v 240 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b230 : v 230 := u8x0 (d10006 v h) b43 b3 b240 b18 b235 b199 (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u5x5 h.g18.c2249 b43 b73 b74 b75 b76

theorem d10008 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 36 ∨ v 44 ∨ v 41 ∨ v 3 ∨ v 240 ∨ v 168 ∨ v 132 ∨ v 273 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b8 : v 8 := u5x0 h.g38.c4956 b122 b44 (neg2 b204) b230
  have b11 : ¬ v 11 := u7x0 (d9993 v h) b168 b240 (neg2 b49) b132 (neg2 b5) (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  exact u6x6 (d10001 v h) (neg2 b194) b11 b305 b4 b273 b2

theorem d10009 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 283 ∨ v 367 ∨ v 339 ∨ v 365 ∨ v 337 ∨ v 281 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10010 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 240 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b34 : v 34 := u5x1 h.g35.c4510 b18 (neg2 b158) b199 b235
  have b43 : v 43 := u7x0 (d10007 v h) b3 b240 b18 b235 b199 (neg2 b1)
  have b36 : v 36 := u8x0 (d10004 v h) b230 b3 b240 b18 b235 b199 (neg2 b1)
  have b41 : ¬ v 41 := u4x2 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b43)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  exact u12x12 (d10008 v h) b230 (neg2 b36) b44 b41 b3 b240 b168 b132 b273 (neg2 b5) (neg2 b34) (neg2 b1)

theorem d10011 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u4x2 h.g38.c4853 b132 b168 b240
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b230 : ¬ v 230 := u12x0 (d10009 v h) b283 b367 b339 b365 b337 b281 b282 b338 b366 b74 b18
  have b3 : v 3 := u6x0 (d10010 v h) b240 b18 b235 b199 (neg2 b1)
  have b6 : ¬ v 6 := u4x3 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b3)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b36 : v 36 := u5x1 h.g39.c5070 b20 b163 b199 b235
  have b43 : ¬ v 43 := u4x2 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b44)
  have b33 : ¬ v 33 := u4x2 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b36)
  have b194 : v 194 := u5x3 h.g37.c4736 b6 (neg2 b127) b43 b230
  have b51 : v 51 := u5x3 h.g37.c4742 b6 (neg2 b127) b43 b230
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b26 : v 26 := u5x0 h.g36.c4540 b132 (neg2 b158) (neg2 b194) b240
  have b49 : ¬ v 49 := u4x2 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b51)
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b25 : v 25 := u5x0 h.g34.c4344 b33 b168 b49 b240
  exact u15x15 (d9951 v h) (neg2 b26) b307 b305 (neg2 b3) (neg2 b276) (neg2 b51) (neg2 b25) b168 b240 b163 b132 b18 b235 b199 b2

theorem d10012 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 235 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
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
  have b127 : v 127 := u5x1 h.g35.c4456 b18 (neg2 b158) b199 b235
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b136 : ¬ v 136 := u4x0 (d9173 v h) (neg2 b265) (neg2 b17) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b365 : ¬ v 365 := u3x0 h.g54.c7294 (neg2 b127) b19
  have b7 : v 7 := u5x0 (d9999 v h) b18 b235 b199 (neg2 b1)
  have b20 : ¬ v 20 := u4x3 h.g0.c31 (neg2 b1) (neg2 b7) (neg2 b17)
  have b132 : ¬ v 132 := u3x1 h.g45.c6466 (neg2 b265) b20
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b168 : ¬ v 168 := u5x0 (d10003 v h) b18 b235 b199 (neg2 b1)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b240 : v 240 := u5x0 (d10011 v h) b18 b235 b199 (neg2 b1)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b339 : ¬ v 339 := u3x0 h.g51.c7079 (neg2 b204) b20
  have b367 : ¬ v 367 := u3x0 h.g54.c7311 (neg2 b204) b20
  have b283 : ¬ v 283 := u3x0 h.g47.c6615 (neg2 b204) b20
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10013 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 49 ∨ v 323 ∨ ¬ v 20 ∨ v 36 ∨ v 3 ∨ v 7 ∨ ¬ v 168 ∨ ¬ v 18 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : ¬ v 248 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b308 : ¬ v 308 := u2x0 h.g48.c6818 b248
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b52 : v 52 := u9x8 (d8882 v h) (neg2 b168) b379 b351 b323 b89 b381 b325 b353
  have b50 : ¬ v 50 := u4x2 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b52)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  exact u6x6 (d9029 v h) (neg2 b158) b90 b381 b353 b49 b50

theorem d10014 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 9 ∨ v 11 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 204 ∨ v 273 ∨ ¬ v 34 ∨ v 306 ∨ v 362 ∨ v 334 ∨ v 36 ∨ v 3 ∨ v 240 ∨ v 7 ∨ ¬ v 168 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6558 (neg2 b248) b11
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  have b38 : v 38 := u5x1 h.g41.c5484 b11 b153 b54 (neg2 b248)
  exact u8x8 (d9908 v h) (neg2 b37) (neg2 b46) (neg2 b38) b204 (neg2 b26) b240 b132 (neg2 b34)

theorem d10015 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 276 ∨ v 379 ∨ v 351 ∨ ¬ v 49 ∨ v 9 ∨ ¬ v 41 ∨ v 11 ∨ v 204 ∨ ¬ v 34 ∨ v 306 ∨ v 3 ∨ v 240 ∨ v 132 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b276 : v 276 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  exact u18x18 (d9967 v h) (neg2 b276) b352 b380 b9 b11 b306 (neg2 b41) (neg2 b26) b204 b153 b3 b240 b379 b351 (neg2 b49) b132 (neg2 b34) (neg2 b70)

end Cached8101.EightSquare
