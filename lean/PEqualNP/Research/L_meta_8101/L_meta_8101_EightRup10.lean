import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup09

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10556 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 8 ∨ ¬ v 20 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b208 : ¬ v 208 := u17x0 (d10554 v h) (neg2 b34) b310 b366 b338 b368 b340 b312 (neg2 b8) (neg2 b20) (neg2 b7) b5 b3 b153 b306 (neg2 b18) b17
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b270 : ¬ v 270 := u5x0 (d10555 v h) (neg2 b34) (neg2 b35) (neg2 b163) (neg2 b158)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  exact u4x4 (d9776 v h) (neg2 b136) (neg2 b269) (neg2 b25) (neg2 b1)

theorem d10557 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 20 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b34 : ¬ v 34 := u7x0 (d10556 v h) (neg2 b8) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b225 : v 225 := u5x4 h.g34.c4420 b2 b34 b153 b189
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : v 11 := u13x1 (d10130 v h) (neg2 b225) b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u5x5 h.g41.c5525 b12 b122 b46 (neg2 b212) b230

theorem d10558 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b8 : ¬ v 8 := u7x0 (d10557 v h) (neg2 b41) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b60 : v 60 := u5x4 h.g38.c4955 b8 b122 b44 b194
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b61 : v 61 := u5x0 (d9842 v h) b57 b58 (neg2 b208) (neg2 b158)
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b21 : ¬ v 21 := u4x1 h.g6.c495 (neg2 b20) (neg2 b60) (neg2 b61)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b34 : v 34 := u5x1 h.g35.c4430 b2 (neg2 b158) b189 (neg2 b230)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b34) (neg2 b35)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u12x12 (d9537 v h) b21 b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5

theorem d10559 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 20 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b41 : ¬ v 41 := u6x0 (d10558 v h) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b8 : ¬ v 8 := u7x1 (d10556 v h) (neg2 b34) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b22 : ¬ v 22 := u4x3 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20)
  have b44 : v 44 := u5x2 h.g38.c4955 b8 b122 b194 b60
  have b46 : v 46 := u7x0 (d7829 v h) b22 (neg2 b1) (neg2 b275) (neg2 b57) b199 b127
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d10560 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b41 : ¬ v 41 := u6x0 (d10558 v h) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b34 : ¬ v 34 := u6x0 (d10559 v h) (neg2 b20) b204 b3 b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b42 : v 42 := u5x0 (d10288 v h) b34 b41 b3 b2
  have b33 : v 33 := u5x0 (d10437 v h) b41 b34 b3 b2
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b52 : ¬ v 52 := u4x3 h.g5.c457 (neg2 b18) (neg2 b20) (neg2 b50)
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b36 : ¬ v 36 := u4x3 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b8 : v 8 := u5x0 h.g39.c5015 b36 b44 b52 b60
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  exact u4x4 h.g2.c205 (neg2 b4) (neg2 b8) (neg2 b18) (neg2 b20)

theorem d10561 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 8 ∨ ¬ v 34 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  have b240 : ¬ v 240 := u5x4 h.g39.c5035 b20 b127 b44 b199
  have b376 : ¬ v 376 := u3x0 h.g55.c7386 (neg2 b132) b44
  have b348 : ¬ v 348 := u3x0 h.g52.c7154 (neg2 b132) b44
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b29 : v 29 := u5x0 h.g41.c5395 b37 b168 b204 b240
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b160 : v 160 := u16x7 (d10500 v h) (neg2 b275) b59 (neg2 b8) b382 b354 b326 b93 (neg2 b60) b19 (neg2 b163) b5 b3 (neg2 b7) (neg2 b235) (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b377 : ¬ v 377 := u3x0 h.g55.c7395 (neg2 b208) b45
  have b349 : ¬ v 349 := u3x0 h.g52.c7163 (neg2 b208) b45
  have b42 : v 42 := u3x2 h.g22.c3107 (neg2 b102) (neg2 b86)
  have b43 : v 43 := u8x0 (d10452 v h) b349 b377 b155 b348 b376 (neg2 b235) b2
  exact u4x4 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b42) (neg2 b43)

theorem d10562 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 34 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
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
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b41 : ¬ v 41 := u7x0 (d10561 v h) (neg2 b8) (neg2 b34) b204 b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b9 : v 9 := u5x0 h.g39.c5155 b37 b153 (neg2 b208) b225
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  exact u3x3 h.g48.c6815 (neg2 b307) (neg2 b208) b10

theorem d10563 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u6x0 (d10562 v h) (neg2 b34) b204 b3 b199 (neg2 b1)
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
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  have b11 : v 11 := u8x1 (d10222 v h) b4 b44 b273 (neg2 b132) b8 b305 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g2.c188 (neg2 b7) (neg2 b11) (neg2 b60)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b38 : v 38 := u5x1 h.g42.c5740 b30 b46 b204 b62
  have b22 : v 22 := u5x0 h.g42.c5605 b127 b46 b199 b62
  exact u4x4 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34) (neg2 b38)

theorem d10564 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b41 : ¬ v 41 := u6x0 (d10563 v h) (neg2 b34) b204 b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b9 : v 9 := u5x0 h.g39.c5155 b37 b153 (neg2 b208) b225
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  exact u5x5 h.g41.c5400 b29 b37 b168 (neg2 b208) b61

theorem d10565 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 160 ∨ v 57 ∨ ¬ v 60 ∨ v 34 ∨ ¬ v 275 ∨ ¬ v 7 ∨ v 5 ∨ v 3 ∨ v 306 ∨ ¬ v 163 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b94 : v 94 := u14x7 (d9404 v h) (neg2 b275) b382 b354 b93 b160 (neg2 b8) (neg2 b60) b3 (neg2 b7) (neg2 b235) (neg2 b163) b59 b5
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b328 : v 328 := u4x3 h.g50.c6992 (neg2 b94) b326 b327
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b61 : v 61 := u3x2 h.g50.c6989 (neg2 b328) (neg2 b208)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b10 : ¬ v 10 := u4x1 h.g4.c355 (neg2 b8) (neg2 b60) (neg2 b61)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d10566 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u5x0 (d10564 v h) b204 b3 b199 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b7 : v 7 := u9x0 (d10553 v h) b204 b5 b3 (neg2 b266) b17 (neg2 b235) b272 b2
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  have b240 : ¬ v 240 := u5x4 h.g39.c5035 b20 b127 b44 b199
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b26 : v 26 := u5x0 h.g36.c4591 b34 (neg2 b158) b204 b240
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b8 : ¬ v 8 := u13x0 (d10565 v h) b160 b57 (neg2 b60) b34 (neg2 b275) (neg2 b7) b5 b3 b306 (neg2 b163) (neg2 b235) b2
  have b230 : v 230 := u5x4 h.g38.c4953 b8 b122 b44 b194
  have b189 : v 189 := u5x3 h.g35.c4439 b2 b34 b42 (neg2 b230)
  have b50 : v 50 := u5x3 h.g35.c4445 b2 b34 b42 (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  exact u4x4 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d10567 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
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
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b20 : ¬ v 20 := u5x0 (d10560 v h) b204 b3 b199 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : ¬ v 34 := u5x0 (d10564 v h) b204 b3 b199 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d10566 v h) b204 b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b26 : v 26 := u5x0 h.g36.c4592 b34 (neg2 b158) b204 (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  exact u4x4 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d10568 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 34 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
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
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b240 : ¬ v 240 := u5x4 h.g38.c4912 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b168 : ¬ v 168 := u11x3 (d10447 v h) (neg2 b34) b240 (neg2 b20) b306 (neg2 b18) (neg2 b163) b5 b3 b7 b2
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b8 : v 8 := u3x2 h.g48.c6814 (neg2 b307) (neg2 b204)
  have b30 : v 30 := u5x0 h.g42.c5669 b132 b168 (neg2 b212) b240
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b25 : ¬ v 25 := u4x2 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b30)
  have b29 : ¬ v 29 := u4x2 h.g0.c79 (neg2 b9) (neg2 b11) (neg2 b30)
  have b49 : v 49 := u4x3 (d8026 v h) b168 b240 b25
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  exact u4x4 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49) (neg2 b53)

theorem d10569 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u5x0 (d10568 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b208 : ¬ v 208 := u17x0 (d10554 v h) (neg2 b34) b310 b366 b338 b368 b340 b312 (neg2 b8) (neg2 b20) (neg2 b7) b5 b3 b153 b306 (neg2 b18) b17
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b61 : v 61 := u5x4 h.g40.c5307 b21 (neg2 b136) b45 b199
  have b299 : ¬ v 299 := u2x0 h.g48.c6744 b172
  have b60 : ¬ v 60 := u4x2 h.g2.c187 (neg2 b7) (neg2 b9) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b298 : ¬ v 298 := u2x0 (d8066 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b59 : ¬ v 59 := u4x3 h.g8.c680 (neg2 b34) (neg2 b35) (neg2 b58)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  exact u10x10 (d9191 v h) b60 b298 b354 b382 b326 b299 b327 b383 b355 (neg2 b204)

theorem d10570 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d10568 v h) (neg2 b34) b3 b199 (neg2 b1)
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
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b8 : ¬ v 8 := u6x0 (d10569 v h) (neg2 b41) (neg2 b34) b3 b199 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10571 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 326 ∨ v 382 ∨ v 354 ∨ v 384 ∨ v 328 ∨ v 356 ∨ v 60 ∨ v 231 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b326 : ¬ v 326 := fun z => rejected (Or.inr (Or.inl z))
  have b382 : ¬ v 382 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b384 : ¬ v 384 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b356 : ¬ v 356 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b327 : ¬ v 327 := u3x0 h.g50.c6980 (neg2 b168) b60
  have b383 : ¬ v 383 := u3x0 h.g56.c7444 (neg2 b168) b60
  have b355 : ¬ v 355 := u3x0 h.g53.c7212 (neg2 b168) b60
  have b94 : ¬ v 94 := u4x0 h.g50.c6992 b326 b327 b328
  have b96 : ¬ v 96 := u4x0 h.g56.c7456 b382 b383 b384
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  have b232 : ¬ v 232 := u2x0 h.g31.c3963 b94
  have b234 : ¬ v 234 := u2x0 h.g31.c3979 b96
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  exact u5x5 h.g31.c3987 (neg2 b235) b231 b232 b233 b234

theorem d10572 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 34 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u5x0 (d10568 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d10570 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b328 : ¬ v 328 := u3x0 h.g50.c6988 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b293 : ¬ v 293 := u2x0 h.g47.c6694 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b313 : ¬ v 313 := u2x0 (d7651 v h) (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b354 : ¬ v 354 := u3x0 h.g53.c7205 (neg2 b136) b61
  have b382 : ¬ v 382 := u3x0 h.g56.c7437 (neg2 b136) b61
  have b326 : ¬ v 326 := u3x0 h.g50.c6973 (neg2 b136) b61
  have b45 : v 45 := u5x2 h.g40.c5307 b21 (neg2 b136) b199 b61
  have b44 : ¬ v 44 := u4x2 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b45)
  have b240 : ¬ v 240 := u5x1 (d8963 v h) (neg2 b204) b41 b44 b292
  have b377 : ¬ v 377 := u3x0 h.g55.c7394 (neg2 b204) b44
  have b349 : ¬ v 349 := u3x0 h.g52.c7162 (neg2 b204) b44
  have b43 : v 43 := u8x0 (d10452 v h) b349 b377 b155 b348 b376 (neg2 b235) b2
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b230 : ¬ v 230 := u9x4 (d10215 v h) b42 b349 b377 b293 b348 b376 b292 (neg2 b102)
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b168 : ¬ v 168 := u10x0 (d10571 v h) b326 b382 b354 b384 b328 b356 b60 b231 (neg2 b235)
  have b29 : v 29 := u5x0 h.g41.c5374 (neg2 b136) b168 b53 b240
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b27 : ¬ v 27 := u4x0 h.g6.c547 (neg2 b29) (neg2 b43) (neg2 b45)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  have b370 : ¬ v 370 := u3x0 h.g54.c7335 (neg2 b163) b27
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  exact u13x13 (d9282 v h) (neg2 b235) b44 b342 b314 b370 b371 b343 b315 b369 b341 b313 b77 b27

theorem d10573 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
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
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b7 : v 7 := u5x0 (d10568 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b41 : ¬ v 41 := u5x0 (d10570 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b208 : v 208 := u5x0 (d10572 v h) (neg2 b34) b3 b199 (neg2 b1)
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  exact u5x5 h.g39.c5155 b9 b37 b153 (neg2 b208) b225

theorem d10574 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 7 ∨ v 34 ∨ ¬ v 204 ∨ v 5 ∨ v 3 ∨ v 306 ∨ ¬ v 18 ∨ ¬ v 163 ∨ v 17 ∨ ¬ v 235 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : v 36 := u9x0 (d10145 v h) b34 b306 (neg2 b20) b3 (neg2 b204) b7 (neg2 b18) b2
  have b19 : ¬ v 19 := u4x0 (d9352 v h) (neg2 b36) (neg2 b20) b5
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d10575 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ v 7 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b20 : ¬ v 20 := u12x0 (d10574 v h) b7 b34 (neg2 b204) b5 b3 b306 (neg2 b18) (neg2 b163) b17 (neg2 b235) b2
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4913 b7 b36 b153 (neg2 b204)
  have b33 : v 33 := u8x1 (d10455 v h) b36 b345 b317 b373 (neg2 b204) b153 b7
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b43 : ¬ v 43 := u4x3 h.g7.c618 (neg2 b33) (neg2 b35) (neg2 b41)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b44 : v 44 := u8x0 (d10541 v h) (neg2 b136) b155 b43 (neg2 b41) (neg2 b204) (neg2 b235) (neg2 b1)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  have b46 : ¬ v 46 := u10x0 (d10244 v h) b4 (neg2 b212) b336 b364 (neg2 b41) (neg2 b44) (neg2 b8) b3 (neg2 b1)
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d10576 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 7 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b20 : ¬ v 20 := u12x0 (d10574 v h) b7 b34 (neg2 b204) b5 b3 b306 (neg2 b18) (neg2 b163) b17 (neg2 b235) b2
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b240 : ¬ v 240 := u5x2 (d10444 v h) b8 b306 (neg2 b204) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b49 : v 49 := u4x3 (d9486 v h) b51 (neg2 b163) (neg2 b235)
  have b53 : v 53 := u5x3 h.g41.c5347 b29 b132 b168 b240
  exact u4x4 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49) (neg2 b53)

theorem d10577 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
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
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b20 : ¬ v 20 := u12x0 (d10574 v h) b7 b34 (neg2 b204) b5 b3 b306 (neg2 b18) (neg2 b163) b17 (neg2 b235) b2
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b8 : v 8 := u5x0 (d10576 v h) b7 b3 b199 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b41 : ¬ v 41 := u6x1 (d10575 v h) (neg2 b8) b7 b3 b199 (neg2 b1)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  exact u4x4 (d8012 v h) (neg2 b225) b17 b199 b41

theorem d10578 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 8 ∨ ¬ v 41 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x0 (d10577 v h) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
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
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b4 : ¬ v 4 := u4x0 h.g2.c205 (neg2 b8) (neg2 b18) (neg2 b20)
  have b19 : ¬ v 19 := u4x2 h.g2.c210 (neg2 b6) (neg2 b8) (neg2 b20)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b11 : v 11 := u13x1 (d10130 v h) (neg2 b225) b366 b338 b362 b334 b306 b17 (neg2 b20) b5 b3 (neg2 b8) b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  exact u5x5 h.g41.c5525 b12 b122 b46 (neg2 b212) b230

theorem d10579 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 41 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u4x0 (d10577 v h) b3 b199 (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b82 : ¬ v 82 := u3x1 h.g22.c3106 (neg2 b102) b34
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10552 v h) b3 b199 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b20 : ¬ v 20 := u6x0 (d10578 v h) (neg2 b8) (neg2 b41) b3 b199 (neg2 b1)
  have b19 : v 19 := u9x0 (d9406 v h) (neg2 b204) b365 b337 b309 b20 (neg2 b235) (neg2 b163) b5
  have b60 : v 60 := u5x4 h.g39.c5039 b20 b127 b44 (neg2 b204)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b290 : ¬ v 290 := u3x0 h.g47.c6673 (neg2 b204) b36
  have b374 : ¬ v 374 := u3x0 h.g55.c7369 (neg2 b204) b36
  have b346 : ¬ v 346 := u3x0 h.g52.c7137 (neg2 b204) b36
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b225 : v 225 := u5x4 h.g34.c4429 b2 b34 (neg2 b158) b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b12 : ¬ v 12 := u4x3 h.g0.c20 (neg2 b7) (neg2 b11) (neg2 b8)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  exact u5x5 h.g41.c5525 b12 b122 b46 (neg2 b212) b230

theorem d10580 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b291 : ¬ v 291 := u3x0 h.g47.c6679 (neg2 b230) b34
  have b347 : ¬ v 347 := u3x0 h.g52.c7143 (neg2 b230) b34
  have b375 : ¬ v 375 := u3x0 h.g55.c7375 (neg2 b230) b34
  have b319 : ¬ v 319 := u3x0 h.g50.c6911 (neg2 b230) b34
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b36 : v 36 := u10x0 (d10548 v h) b289 b373 b345 b317 b319 b375 b347 b291 (neg2 b204)
  have b33 : v 33 := u8x0 (d7796 v h) b375 b347 b319 (neg2 b189) b373 b345 b317
  exact u4x4 h.g1.c87 (neg2 b1) (neg2 b7) (neg2 b33) (neg2 b36)

theorem d10581 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u4x0 (d10577 v h) b3 b199 (neg2 b1)
  have b230 : ¬ v 230 := u5x0 (d10580 v h) (neg2 b7) b34 (neg2 b204) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b8 : ¬ v 8 := u5x0 (d10579 v h) (neg2 b41) b3 b199 (neg2 b1)
  exact u5x5 h.g38.c4956 b8 b122 b44 (neg2 b204) b230

theorem d10582 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b204 : v 204 := u4x0 (d10567 v h) b3 b199 (neg2 b1)
  have b34 : ¬ v 34 := u4x0 (d10573 v h) b3 b199 (neg2 b1)
  have b7 : v 7 := u4x0 (d10577 v h) b3 b199 (neg2 b1)
  have b230 : ¬ v 230 := u5x0 (d10580 v h) (neg2 b7) b34 (neg2 b204) (neg2 b1)
  have b41 : ¬ v 41 := u4x0 (d10581 v h) b3 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b189 : ¬ v 189 := u5x3 h.g33.c4143 b3 b122 b41 b230
  exact u5x5 h.g34.c4420 b2 b34 b153 b189 b225

theorem d10583 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 204 ∨ v 5 ∨ ¬ v 3 ∨ ¬ v 266 ∨ v 17 ∨ ¬ v 235 ∨ v 272 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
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
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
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
  have b34 : ¬ v 34 := u5x1 (d10555 v h) (neg2 b270) (neg2 b35) (neg2 b163) (neg2 b158)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  exact u10x10 (d10103 v h) b36 b34 b153 (neg2 b3) (neg2 b20) (neg2 b163) b7 (neg2 b168) (neg2 b18) b2

theorem d10584 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 4 ∨ v 194 ∨ v 273 ∨ ¬ v 132 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b273 : ¬ v 273 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b60 : v 60 := u5x4 h.g38.c4955 b8 b122 b44 b194
  have b11 : v 11 := u8x1 (d10222 v h) b4 b44 b273 (neg2 b132) b8 b305 b2
  have b12 : ¬ v 12 := u4x3 h.g0.c5 (neg2 b1) (neg2 b11) (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b62 : ¬ v 62 := u4x3 h.g2.c188 (neg2 b7) (neg2 b11) (neg2 b60)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d10585 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 204 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b7 : v 7 := u9x0 (d10583 v h) b204 b5 (neg2 b3) (neg2 b266) b17 (neg2 b235) b272 b2
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b41 : ¬ v 41 := u8x0 (d10584 v h) b4 b194 b273 (neg2 b132) (neg2 b7) (neg2 b3) (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b9 : v 9 := u5x0 h.g39.c5155 b37 b153 (neg2 b208) b225
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5397 b29 b37 b168 b204 b61

theorem d10586 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b204 : ¬ v 204 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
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
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b7 : v 7 := u9x0 (d10583 v h) b204 b5 (neg2 b3) (neg2 b266) b17 (neg2 b235) b272 b2
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b25 : v 25 := u2x1 (d8058 v h) (neg2 b269)
  have b305 : ¬ v 305 := u3x0 h.g48.c6798 (neg2 b132) b8
  have b136 : ¬ v 136 := u4x0 (d9776 v h) (neg2 b269) (neg2 b25) (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b35 : v 35 := u5x1 h.g38.c4827 b27 b168 b204 (neg2 b235)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b34 : ¬ v 34 := u4x0 (d10585 v h) b204 b199 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b44 : v 44 := u7x2 (d10236 v h) b33 (neg2 b132) b34 b8 b153 b2
  have b41 : ¬ v 41 := u4x2 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b44)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b11 : ¬ v 11 := u7x0 (d10519 v h) b230 (neg2 b44) b194 (neg2 b3) (neg2 b7) (neg2 b1)
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b240 : ¬ v 240 := u3x1 h.g48.c6822 (neg2 b308) b8
  have b26 : v 26 := u5x0 h.g36.c4591 b34 (neg2 b158) b204 b240
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b51 : v 51 := u4x0 (d9486 v h) (neg2 b163) (neg2 b235) b49
  have b19 : ¬ v 19 := u4x1 h.g5.c456 (neg2 b18) (neg2 b50) (neg2 b51)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u8x8 (d9326 v h) (neg2 b235) (neg2 b189) b310 b366 b338 b19 b17 b5

theorem d10587 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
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
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b305 : ¬ v 305 := u3x0 h.g48.c6799 (neg2 b136) b10
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b189 : ¬ v 189 := u8x1 (d9326 v h) (neg2 b235) b310 b366 b338 b19 b17 b5
  have b36 : ¬ v 36 := u4x3 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34)
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b225 : v 225 := u5x4 h.g38.c4911 b7 b36 b153 (neg2 b204)
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b51 : ¬ v 51 := u7x0 (d10292 v h) (neg2 b35) (neg2 b34) (neg2 b225) (neg2 b3) (neg2 b6) b2
  have b41 : v 41 := u4x3 (d8012 v h) (neg2 b225) b17 b199
  have b8 : ¬ v 8 := u12x4 (d10293 v h) (neg2 b34) (neg2 b225) b153 (neg2 b20) (neg2 b204) b7 (neg2 b3) (neg2 b163) b5 (neg2 b18) b2
  have b49 : v 49 := u4x3 (d9486 v h) b51 (neg2 b163) (neg2 b235)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b230 : v 230 := u5x4 h.g40.c5230 b10 (neg2 b136) b45 b53
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10588 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ ¬ v 41 ∨ ¬ v 136 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b320 : ¬ v 320 := u3x0 h.g50.c6923 (neg2 b136) b45
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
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
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b322 : ¬ v 322 := u3x0 h.g50.c6937 (neg2 b235) b43
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b321 : ¬ v 321 := u3x0 h.g50.c6930 (neg2 b204) b44
  have b155 : v 155 := u8x2 (d10541 v h) b44 (neg2 b136) b43 (neg2 b41) (neg2 b204) (neg2 b235) (neg2 b1)
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u2x2 h.g25.c3466 (neg2 b155) b86

theorem d10589 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 41 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x0 (d10587 v h) b7 b199 (neg2 b1)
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
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  have b230 : ¬ v 230 := u5x4 h.g35.c4430 b2 b34 (neg2 b158) b189
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b194 : v 194 := u6x2 (d10298 v h) (neg2 b9) b230 (neg2 b41) (neg2 b3) (neg2 b1)
  exact u5x5 (d10235 v h) (neg2 b194) b33 b34 b153 b2

theorem d10590 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 189 ∨ v 5 ∨ ¬ v 163 ∨ v 17 ∨ ¬ v 235 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u8x8 (d9326 v h) (neg2 b235) (neg2 b189) b310 b366 b338 b19 b17 b5

theorem d10591 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x0 (d10587 v h) b7 b199 (neg2 b1)
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c4 (neg2 b1) (neg2 b9) (neg2 b3)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b44 : v 44 := u5x0 (d10588 v h) (neg2 b41) (neg2 b136) b199 (neg2 b1)
  have b189 : v 189 := u5x0 (d10589 v h) (neg2 b41) b7 b199 (neg2 b1)
  have b225 : ¬ v 225 := u10x4 (d10310 v h) (neg2 b189) b345 b317 b373 b17 (neg2 b3) (neg2 b6) (neg2 b163) b5
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b194 : ¬ v 194 := u5x3 h.g35.c4432 b2 b34 (neg2 b158) b225
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b230 : v 230 := u5x4 h.g40.c5224 b10 (neg2 b136) b45 b194
  exact u7x7 (d10106 v h) (neg2 b230) (neg2 b189) b33 b345 b317 b373 b34

theorem d10592 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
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
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b34 : ¬ v 34 := u4x0 (d10587 v h) b7 b199 (neg2 b1)
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b41 : ¬ v 41 := u4x0 (d10591 v h) b7 b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b36 : v 36 := u5x1 h.g38.c4911 b7 b153 (neg2 b204) b225
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b19 : v 19 := u6x0 (d10590 v h) (neg2 b189) b5 (neg2 b163) b17 (neg2 b235)
  have b35 : v 35 := u6x0 (d9448 v h) (neg2 b163) b17 (neg2 b235) b59 b5
  have b4 : ¬ v 4 := u4x0 h.g2.c204 (neg2 b6) (neg2 b18) (neg2 b19)
  have b33 : ¬ v 33 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b35)
  have b8 : ¬ v 8 := u4x1 h.g3.c266 (neg2 b6) (neg2 b35) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b230 : ¬ v 230 := u7x0 (d10106 v h) (neg2 b189) b33 b345 b317 b373 b34
  have b43 : v 43 := u6x1 (d10475 v h) (neg2 b189) b41 b155 (neg2 b235) b2
  have b44 : v 44 := u5x2 h.g38.c4956 b8 b122 (neg2 b204) b230
  exact u4x4 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43) (neg2 b44)

theorem d10593 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b7 : v 7 := u3x0 (d10592 v h) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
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
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b44 : ¬ v 44 := u4x3 h.g1.c115 (neg2 b1) (neg2 b7) (neg2 b41)
  have b230 : v 230 := u5x4 h.g38.c4956 b8 b122 b44 (neg2 b204)
  have b60 : v 60 := u5x4 h.g38.c4958 b8 b122 b44 (neg2 b204)
  have b136 : ¬ v 136 := u5x2 (d10588 v h) b44 (neg2 b41) b199 (neg2 b1)
  have b34 : v 34 := u5x2 (d10580 v h) (neg2 b230) (neg2 b7) (neg2 b204) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b60)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b58 : ¬ v 58 := u4x2 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b60)
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b61 : v 61 := u5x0 (d9842 v h) b57 b58 (neg2 b208) (neg2 b158)
  exact u4x4 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60) (neg2 b61)

theorem d10594 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 20 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 368 ∨ v 340 ∨ v 312 ∨ ¬ v 34 ∨ v 225 ∨ ¬ v 7 ∨ v 5 ∨ v 153 ∨ ¬ v 18 ∨ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b368 : ¬ v 368 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b312 : ¬ v 312 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b21 : v 21 := u10x1 (d9481 v h) (neg2 b208) b310 b366 b338 b17 b368 b340 b312 b5
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  exact u5x5 h.g39.c5155 b9 b37 b153 (neg2 b208) b225

theorem d10595 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b7 : v 7 := u3x0 (d10592 v h) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b41 : ¬ v 41 := u3x0 (d10593 v h) b199 (neg2 b1)
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b44 : v 44 := u5x2 h.g38.c4958 b8 b122 (neg2 b204) b60
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b276 : ¬ v 276 := u3x0 h.g46.c6556 (neg2 b235) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b208 : ¬ v 208 := u15x0 (d10594 v h) (neg2 b20) b310 b366 b338 b368 b340 b312 (neg2 b34) b225 (neg2 b7) b5 b153 (neg2 b18) b17
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c47 (neg2 b7) (neg2 b9) (neg2 b20)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b45 : ¬ v 45 := u4x3 h.g1.c131 (neg2 b7) (neg2 b9) (neg2 b44)
  exact u5x5 h.g40.c5307 b21 (neg2 b136) b45 b199 b61

theorem d10596 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b235 : v 235 := u3x0 (d10386 v h) b199 (neg2 b1)
  have b17 : ¬ v 17 := u3x0 (d10521 v h) b199 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b153 : ¬ v 153 := u3x1 h.g45.c6472 (neg2 b266) b17
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b3 : v 3 := u3x0 (d10582 v h) b199 (neg2 b1)
  have b5 : ¬ v 5 := u4x1 h.g0.c2 (neg2 b1) (neg2 b3) (neg2 b6)
  have b204 : v 204 := u3x0 (d10586 v h) b199 (neg2 b1)
  have b7 : v 7 := u3x0 (d10592 v h) b199 (neg2 b1)
  have b8 : ¬ v 8 := u4x3 h.g0.c3 (neg2 b1) (neg2 b7) (neg2 b3)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b41 : ¬ v 41 := u3x0 (d10593 v h) b199 (neg2 b1)
  have b225 : ¬ v 225 := u4x0 (d8012 v h) b17 b199 b41
  have b57 : v 57 := u4x1 (d8013 v h) b41 b17 b199
  have b60 : ¬ v 60 := u4x3 h.g2.c171 (neg2 b1) (neg2 b7) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b299 : ¬ v 299 := u3x0 h.g48.c6747 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  have b132 : ¬ v 132 := u7x0 (d10550 v h) b327 b299 b383 b355 b60 (neg2 b204)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b34 : ¬ v 34 := u3x0 (d10595 v h) b199 (neg2 b1)
  have b189 : v 189 := u5x3 h.g34.c4420 b2 b34 b153 b225
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b19 : v 19 := u6x0 (d10590 v h) (neg2 b189) b5 (neg2 b163) b17 (neg2 b235)
  have b25 : v 25 := u3x2 h.g45.c6513 (neg2 b271) (neg2 b189)
  have b51 : ¬ v 51 := u4x3 h.g5.c456 (neg2 b18) (neg2 b19) (neg2 b50)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  exact u5x5 h.g37.c4779 b27 b132 b168 b51 (neg2 b235)

theorem d10597 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 43 ∨ ¬ v 5 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b27 : ¬ v 27 := u6x1 (d10049 v h) b204 b240 (neg2 b5) b132 (neg2 b1)
  exact u5x5 h.g37.c4793 b27 b132 b43 (neg2 b199) b240

theorem d10598 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 212 ∨ v 194 ∨ ¬ v 6 ∨ v 18 ∨ ¬ v 17 ∨ v 266 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b265 : ¬ v 265 := u9x4 (d10392 v h) (neg2 b11) (neg2 b6) (neg2 b41) b194 b18 (neg2 b5) (neg2 b17) (neg2 b1)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d10599 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 225 ∨ ¬ v 6 ∨ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : ¬ v 11 := u10x0 (d10598 v h) (neg2 b212) b194 (neg2 b6) b18 (neg2 b17) b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b326 : ¬ v 326 := u2x0 h.g50.c6968 b140
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : v 22 := u5x0 h.g42.c5642 b38 b163 (neg2 b212) b235
  have b62 : v 62 := u5x4 h.g41.c5482 b11 b38 b153 (neg2 b212)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b60 : ¬ v 60 := u4x2 h.g4.c356 (neg2 b8) (neg2 b12) (neg2 b62)
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b328 : ¬ v 328 := u3x0 h.g50.c6987 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b168 : ¬ v 168 := u9x1 (d9087 v h) b60 b382 b354 b326 b93 b356 b328 b384
  exact u4x4 (d8022 v h) b168 b204 b25 b57

theorem d10600 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 6 ∨ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b36 : ¬ v 36 := u14x0 (d10599 v h) (neg2 b225) (neg2 b6) b18 (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b204 (neg2 b1)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b52 : v 52 := u5x3 h.g38.c4915 b7 b36 b153 (neg2 b240)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b127 : ¬ v 127 := u12x10 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) b51
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  exact u4x4 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50) (neg2 b52)

theorem d10601 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 208 ∨ v 44 ∨ ¬ v 20 ∨ v 189 ∨ v 225 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ v 43 ∨ v 153 ∨ v 7 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b21 : ¬ v 21 := u7x2 (d9533 v h) b225 b9 b189 b153 (neg2 b20) b7
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b127 : v 127 := u5x1 h.g40.c5263 b21 b163 (neg2 b208) b235
  exact u6x6 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b44 b292

theorem d10602 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 44 ∨ ¬ v 20 ∨ v 189 ∨ v 225 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ v 43 ∨ v 153 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : ¬ v 44 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b9 : v 9 := u13x0 (d10601 v h) (neg2 b208) b44 (neg2 b20) b189 b225 b235 b163 (neg2 b240) b43 b153 b7 (neg2 b199)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b136 : ¬ v 136 := u5x1 h.g40.c5290 b21 b163 (neg2 b208) b235
  have b127 : v 127 := u5x1 h.g40.c5263 b21 b163 (neg2 b208) b235
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  exact u6x6 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b44 b292

theorem d10603 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 155 ∨ v 189 ∨ v 225 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ v 153 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b378 : ¬ v 378 := u3x0 h.g55.c7402 (neg2 b240) b44
  have b350 : ¬ v 350 := u3x0 h.g52.c7170 (neg2 b240) b44
  have b208 : ¬ v 208 := u13x0 (d10602 v h) b44 (neg2 b20) b189 b225 (neg2 b17) b235 b163 (neg2 b240) b43 b153 b7 (neg2 b1)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d10604 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 267 ∨ v 4 ∨ ¬ v 36 ∨ v 225 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b230 : v 230 := u5x4 h.g40.c5200 b10 b122 b45 (neg2 b208)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10605 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 225 ∨ v 18 ∨ ¬ v 8 ∨ v 19 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b20 : ¬ v 20 := u13x0 (d10603 v h) b155 b189 b225 (neg2 b17) b235 b163 (neg2 b240) b43 (neg2 b41) b153 b7 (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b267 : v 267 := u10x8 (d10486 v h) b18 b283 b367 b339 b368 b340 b284 b19 b2
  have b208 : ¬ v 208 := u10x0 (d10604 v h) (neg2 b267) b4 (neg2 b36) b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b337 : ¬ v 337 := u3x0 h.g51.c7064 (neg2 b136) b21
  have b365 : ¬ v 365 := u3x0 h.g54.c7296 (neg2 b136) b21
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  exact u5x5 h.g18.c2303 b43 b45 b74 b75 b76

theorem d10606 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 275 ∨ ¬ v 20 ∨ v 363 ∨ v 335 ∨ v 307 ∨ v 225 ∨ ¬ v 6 ∨ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b22 : ¬ v 22 := u4x3 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20)
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b284 : ¬ v 284 := u3x0 h.g47.c6624 (neg2 b248) b22
  have b340 : ¬ v 340 := u3x0 h.g51.c7089 (neg2 b248) b22
  have b368 : ¬ v 368 := u3x0 h.g54.c7321 (neg2 b248) b22
  have b127 : ¬ v 127 := u6x2 (d8949 v h) (neg2 b240) (neg2 b199) b43 b44 b292
  have b267 : v 267 := u10x8 (d10486 v h) b18 b283 b367 b339 b368 b340 b284 b19 b2
  have b54 : v 54 := u5x3 h.g42.c5592 b22 b127 b163 (neg2 b248)
  have b36 : ¬ v 36 := u10x3 (d10604 v h) (neg2 b208) (neg2 b267) b4 b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b52 : ¬ v 52 := u4x2 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b54)
  exact u5x5 h.g38.c4914 b7 b36 b153 b52 b225

theorem d10607 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 225 ∨ ¬ v 6 ∨ v 18 ∨ ¬ v 8 ∨ v 19 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b52 : v 52 := u5x3 h.g38.c4914 b7 b36 b153 b225
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b50 : ¬ v 50 := u4x2 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b52)
  have b127 : ¬ v 127 := u12x10 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) b51
  exact u5x5 h.g35.c4462 b18 b127 (neg2 b158) b50 b235

theorem d10608 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 230 ∨ ¬ v 6 ∨ v 18 ∨ v 266 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b265 : ¬ v 265 := u3x0 (d10041 v h) (neg2 b136) (neg2 b1)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  exact u3x3 h.g45.c6481 (neg2 b267) (neg2 b194) b18

theorem d10609 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b225 : ¬ v 225 := u14x0 (d10600 v h) (neg2 b6) b18 (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b189 : v 189 := u15x0 (d10605 v h) b225 b18 (neg2 b8) b19 (neg2 b17) b235 b163 (neg2 b240) b43 (neg2 b41) (neg2 b34) b3 b7 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b4 : ¬ v 4 := u15x0 (d10607 v h) b225 (neg2 b6) b18 (neg2 b8) b19 (neg2 b17) b235 (neg2 b240) b43 (neg2 b41) (neg2 b34) b153 b7 (neg2 b1)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b136 : ¬ v 136 := u8x0 (d10608 v h) b230 (neg2 b6) b18 b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b20 : ¬ v 20 := u18x2 (d10606 v h) b4 (neg2 b275) b363 b335 b307 b225 (neg2 b6) b18 (neg2 b8) (neg2 b17) b163 (neg2 b240) (neg2 b5) (neg2 b41) b3 b7 (neg2 b1)
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b284 : ¬ v 284 := u3x0 h.g47.c6623 (neg2 b240) b20
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b267 : v 267 := u10x8 (d10486 v h) b18 b283 b367 b339 b368 b340 b284 b19 b2
  have b36 : ¬ v 36 := u10x3 (d10604 v h) (neg2 b208) (neg2 b267) b4 b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b52 : v 52 := u5x3 h.g38.c4914 b7 b36 b153 b225
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b10 : v 10 := u5x0 h.g40.c5200 b122 b45 (neg2 b208) b230
  have b38 : v 38 := u5x1 h.g41.c5483 b11 b153 b54 b225
  exact u4x4 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37) (neg2 b38)

theorem d10610 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 57 ∨ ¬ v 26 ∨ ¬ v 8 ∨ ¬ v 240 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ v 204 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b168 : ¬ v 168 := u8x5 (d10394 v h) (neg2 b4) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) b153 b7
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d10611 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b6 : ¬ v 6 := u13x0 (d10609 v h) b18 (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b340 : ¬ v 340 := u3x0 h.g51.c7085 (neg2 b230) b18
  have b368 : ¬ v 368 := u3x0 h.g54.c7317 (neg2 b230) b18
  have b284 : ¬ v 284 := u3x0 h.g47.c6621 (neg2 b230) b18
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b267 : v 267 := u10x8 (d10486 v h) b18 b283 b367 b339 b368 b340 b284 b19 b2
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b306 : ¬ v 306 := u10x0 (d10610 v h) b57 (neg2 b26) (neg2 b8) (neg2 b240) (neg2 b34) b153 b7 b204 (neg2 b262)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b4 : v 4 := u3x2 h.g48.c6820 (neg2 b308) (neg2 b230)
  have b189 : v 189 := u15x0 (d10605 v h) b225 b18 (neg2 b8) b19 (neg2 b17) b235 b163 (neg2 b240) b43 (neg2 b41) (neg2 b34) b3 b7 (neg2 b1)
  have b168 : ¬ v 168 := u8x5 (d10394 v h) (neg2 b4) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) b153 b7
  have b25 : v 25 := u5x0 h.g34.c4289 b132 b168 (neg2 b189) b57
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  have b30 : v 30 := u5x0 h.g42.c5667 b132 b168 b204 (neg2 b248)
  have b58 : v 58 := u6x0 (d9168 v h) b356 b328 b384 b57 (neg2 b158)
  have b12 : ¬ v 12 := u4x1 h.g2.c235 (neg2 b4) (neg2 b26) (neg2 b30)
  have b62 : ¬ v 62 := u4x3 h.g7.c599 (neg2 b26) (neg2 b30) (neg2 b58)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d10612 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 212 ∨ v 194 ∨ ¬ v 6 ∨ v 42 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  have b127 : v 127 := u5x1 h.g42.c5606 b22 b46 (neg2 b212) b235
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

theorem d10613 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : ¬ v 11 := u10x0 (d10612 v h) (neg2 b212) b194 (neg2 b6) b42 (neg2 b17) b235 (neg2 b5) (neg2 b41) (neg2 b1)
  have b12 : v 12 := u10x0 (d10129 v h) (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b22 : v 22 := u5x0 h.g42.c5642 b38 b163 (neg2 b212) b235
  have b62 : v 62 := u5x4 h.g41.c5482 b11 b38 b153 (neg2 b212)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b62)
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d10614 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b36 : ¬ v 36 := u13x0 (d10613 v h) (neg2 b225) (neg2 b6) (neg2 b18) (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 (neg2 b1)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b52 : v 52 := u5x3 h.g38.c4915 b7 b36 b153 (neg2 b240)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  exact u5x5 h.g42.c5645 b22 b38 b163 b54 b235

theorem d10615 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 4 ∨ v 189 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 17 ∨ v 235 ∨ v 266 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b11 : ¬ v 11 := u10x0 (d10612 v h) (neg2 b212) b194 (neg2 b6) b42 (neg2 b17) b235 (neg2 b5) (neg2 b41) (neg2 b1)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u3x3 (d10041 v h) (neg2 b265) (neg2 b136) (neg2 b1)

theorem d10616 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 230 ∨ ¬ v 248 ∨ v 4 ∨ ¬ v 36 ∨ v 189 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 266 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b267 : ¬ v 267 := u10x1 (d10604 v h) (neg2 b208) b4 (neg2 b36) b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b46 : v 46 := u9x0 (d9913 v h) b189 (neg2 b248) b194 b11 (neg2 b36) b225 (neg2 b8) b122
  have b292 : ¬ v 292 := u2x0 h.g47.c6686 b136
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b44 : ¬ v 44 := u4x2 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b46)
  exact u6x6 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b44 b292

theorem d10617 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 363 ∨ v 335 ∨ ¬ v 248 ∨ v 362 ∨ v 334 ∨ ¬ v 36 ∨ v 189 ∨ v 225 ∨ ¬ v 8 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d10618 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 266 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u15x0 (d10615 v h) b4 b189 b225 (neg2 b6) (neg2 b18) (neg2 b17) b235 b266 b276 (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b275 : ¬ v 275 := u16x0 (d10616 v h) b230 (neg2 b248) b4 (neg2 b36) b189 b225 (neg2 b6) (neg2 b8) (neg2 b17) b266 (neg2 b240) (neg2 b5) (neg2 b41) b3 (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u9x9 (d9154 v h) b12 b46 (neg2 b248) b363 b335 b362 b334 b3 b42

theorem d10619 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 267 ∨ v 230 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d10620 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 288 ∨ v 286 ∨ ¬ v 194 ∨ ¬ v 30 ∨ ¬ v 52 ∨ v 36 ∨ ¬ v 248 ∨ v 362 ∨ v 334 ∨ v 363 ∨ v 335 ∨ v 225 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ ¬ v 34 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : ¬ v 11 := fun z => rejected (Or.inl z)
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inl z))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b27 : ¬ v 27 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b30)
  have b38 : v 38 := u5x1 h.g41.c5483 b11 b153 b54 b225
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b127 : v 127 := u5x1 h.g42.c5591 b22 b163 b54 b235
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  exact u13x13 (d9402 v h) (neg2 b194) b78 b344 b288 b372 b36 b285 b369 b341 b370 b286 b342 b26

theorem d10621 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 248 ∨ v 362 ∨ v 334 ∨ v 363 ∨ v 335 ∨ ¬ v 6 ∨ v 42 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b362 : ¬ v 362 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b334 : ¬ v 334 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  exact u9x9 (d9154 v h) b12 b46 (neg2 b248) b363 b335 b362 b334 b3 b42

theorem d10622 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 12 ∨ v 11 ∨ ¬ v 248 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 225 ∨ ¬ v 6 ∨ v 81 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 235 ∨ v 163 ∨ ¬ v 240 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b52 : v 52 := u5x3 h.g38.c4914 b7 b36 b153 b225
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b30 : v 30 := u5x0 h.g42.c5667 b132 b168 b204 (neg2 b248)
  have b38 : v 38 := u5x1 h.g41.c5483 b11 b153 b54 b225
  have b27 : ¬ v 27 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b30)
  have b28 : ¬ v 28 := u4x2 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b372 : ¬ v 372 := u3x0 h.g54.c7352 (neg2 b240) b28
  have b127 : v 127 := u5x1 h.g42.c5591 b22 b163 b54 b235
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b369 : ¬ v 369 := u3x0 h.g54.c7327 (neg2 b127) b27
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  have b80 : ¬ v 80 := u5x0 h.g55.c7356 b369 b370 b371 b372
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d10623 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 374 ∨ v 346 ∨ v 318 ∨ v 363 ∨ v 335 ∨ v 307 ∨ v 225 ∨ ¬ v 6 ∨ v 81 ∨ v 42 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b363 : ¬ v 363 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b11 : ¬ v 11 := u12x0 (d10621 v h) (neg2 b248) b362 b334 b363 b335 (neg2 b6) b42 (neg2 b5) (neg2 b41) b3 (neg2 b1)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b36 : v 36 := u20x0 (d10622 v h) (neg2 b12) b11 (neg2 b248) b374 b346 b318 b225 (neg2 b6) b81 (neg2 b18) (neg2 b8) b235 b163 (neg2 b240) (neg2 b34) b153 b7 b204 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b54 : v 54 := u5x3 h.g41.c5483 b11 b38 b153 b225
  have b52 : ¬ v 52 := u4x2 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b54)
  have b127 : v 127 := u5x1 h.g39.c5023 b20 b163 b52 (neg2 b240)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b44 : v 44 := u6x4 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b292
  have b46 : ¬ v 46 := u4x3 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b44)
  have b378 : ¬ v 378 := u3x0 h.g55.c7404 (neg2 b248) b46
  have b294 : ¬ v 294 := u3x0 h.g47.c6707 (neg2 b248) b46
  have b350 : ¬ v 350 := u3x0 h.g52.c7172 (neg2 b248) b46
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b85 : ¬ v 85 := u4x0 h.g47.c6710 b292 b293 b294
  have b87 : ¬ v 87 := u4x0 h.g53.c7174 b348 b349 b350
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d10625 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 9 ∨ v 168 ∨ v 35 ∨ v 33 ∨ v 43 ∨ ¬ v 5 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b25 : v 25 := u5x0 h.g34.c4340 b33 b168 b204 b57
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d10626 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 168 ∨ v 35 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b61 : ¬ v 61 := u9x0 (d10625 v h) (neg2 b9) b168 b35 b33 b43 (neg2 b5) b204 (neg2 b1)
  have b29 : v 29 := u5x0 h.g41.c5361 b132 b45 b204 b61
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b29)
  have b59 : v 59 := u5x4 h.g37.c4777 b27 b132 b168 (neg2 b199)
  have b57 : v 57 := u4x3 (d8022 v h) b168 b204 b25
  exact u4x4 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57) (neg2 b59)

theorem d10627 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b18 : v 18 := u12x0 (d10611 v h) (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b225 : ¬ v 225 := u14x0 (d10614 v h) (neg2 b6) (neg2 b18) (neg2 b8) (neg2 b17) b235 b163 (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 (neg2 b1)
  have b189 : v 189 := u15x0 (d10618 v h) b225 (neg2 b6) (neg2 b18) (neg2 b8) (neg2 b17) b235 b266 (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b4 : v 4 := u22x0 (d10623 v h) b374 b346 b318 b363 b335 b307 b225 (neg2 b6) b81 b42 (neg2 b18) (neg2 b8) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b9 : ¬ v 9 := u9x0 (d10626 v h) b168 b35 b33 (neg2 b5) (neg2 b41) b132 b204 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  exact u4x4 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34) (neg2 b37)

theorem d10628 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b18 : v 18 := u12x0 (d10611 v h) (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : ¬ v 6 := u12x0 (d10627 v h) (neg2 b8) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b306 : ¬ v 306 := u10x0 (d10610 v h) b57 (neg2 b26) (neg2 b8) (neg2 b240) (neg2 b34) b153 b7 b204 (neg2 b262)
  have b168 : v 168 := u4x0 (d8022 v h) b204 b25 b57
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b4 : ¬ v 4 := u8x0 (d10394 v h) (neg2 b34) (neg2 b240) (neg2 b8) (neg2 b26) (neg2 b168) b153 b7
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10629 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 44 ∨ v 18 ∨ ¬ v 6 ∨ v 168 ∨ ¬ v 17 ∨ v 266 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b11 : ¬ v 11 := u10x0 (d10598 v h) (neg2 b212) b194 (neg2 b6) b18 (neg2 b17) b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b230 : v 230 := u8x1 (d10608 v h) (neg2 b136) (neg2 b6) b18 b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b35 : v 35 := u9x2 (d10626 v h) (neg2 b9) b168 b33 (neg2 b5) (neg2 b41) b132 b204 (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b61 : v 61 := u5x4 h.g40.c5199 b10 b122 b45 b194
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  exact u5x5 h.g37.c4777 b27 b132 b168 (neg2 b199) b59

theorem d10630 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 38 ∨ v 35 ∨ ¬ v 12 ∨ ¬ v 6 ∨ ¬ v 272 ∨ v 43 ∨ ¬ v 5 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b272 : v 272 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b25 : v 25 := u3x2 h.g46.c6521 (neg2 b272) (neg2 b225)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  exact u5x5 h.g38.c4849 b27 b35 b43 (neg2 b199) b59

theorem d10631 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 189 ∨ ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b356 : ¬ v 356 := u3x0 h.g53.c7217 (neg2 b189) b57
  have b384 : ¬ v 384 := u3x0 h.g56.c7449 (neg2 b189) b57
  have b328 : ¬ v 328 := u3x0 h.g50.c6985 (neg2 b189) b57
  exact u6x6 (d9168 v h) b58 b356 b328 b384 b57 (neg2 b158)

theorem d10632 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 6 ∨ v 168 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 153 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b306 : v 306 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b189 : v 189 := u10x0 (d10630 v h) b38 b35 (neg2 b12) (neg2 b6) (neg2 b272) b43 (neg2 b5) b153 (neg2 b1)
  have b59 : ¬ v 59 := u6x0 (d10631 v h) (neg2 b189) (neg2 b4) (neg2 b6) (neg2 b5) (neg2 b1)
  have b27 : v 27 := u5x0 h.g38.c4849 b35 b43 (neg2 b199) b59
  have b30 : ¬ v 30 := u4x3 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b58 : v 58 := u5x4 h.g35.c4530 b26 b132 b168 b204
  exact u4x4 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58) (neg2 b62)

theorem d10633 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 10 ∨ ¬ v 136 ∨ ¬ v 36 ∨ v 8 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b61 : v 61 := u5x4 h.g40.c5199 b10 b122 b45 b194
  have b230 : v 230 := u5x4 h.g40.c5224 b10 (neg2 b136) b45 b194
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b59 : ¬ v 59 := u4x2 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b61)
  have b35 : v 35 := u9x3 (d10625 v h) (neg2 b61) (neg2 b9) b168 b33 b43 (neg2 b5) b204 (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b27 : v 27 := u5x0 h.g37.c4795 b132 b43 (neg2 b199) b59
  exact u4x4 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34) (neg2 b35)

theorem d10634 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 8 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b306 : ¬ v 306 := u10x0 (d10632 v h) (neg2 b6) b168 b43 (neg2 b5) (neg2 b34) b153 b132 b204 (neg2 b1)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b275 : ¬ v 275 := u3x0 h.g46.c6550 (neg2 b212) b11
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b194 : v 194 := u11x0 (d10633 v h) b10 (neg2 b136) (neg2 b36) b8 (neg2 b5) (neg2 b41) (neg2 b34) b132 b204 (neg2 b1)
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b4 : v 4 := u5x0 (d9995 v h) (neg2 b194) b305 b308 b2
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u9x9 (d10626 v h) (neg2 b9) b168 b35 b33 (neg2 b5) (neg2 b41) b132 b204 (neg2 b1)

theorem d10635 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 62 ∨ v 310 ∨ v 282 ∨ v 338 ∨ v 366 ∨ v 42 ∨ v 18 ∨ ¬ v 12 ∨ ¬ v 4 ∨ ¬ v 59 ∨ v 19 ∨ ¬ v 17 ∨ v 235 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b50 : ¬ v 50 := u4x2 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b54)
  have b51 : ¬ v 51 := u4x0 h.g9.c772 (neg2 b54) (neg2 b59) (neg2 b62)
  have b127 : v 127 := u5x1 h.g35.c4471 b18 b42 b50 b235
  exact u12x12 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) (neg2 b127) b51

theorem d10636 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 22 ∨ v 58 ∨ ¬ v 62 ∨ v 57 ∨ ¬ v 267 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b61 : v 61 := u5x0 (d9842 v h) b57 b58 (neg2 b208) (neg2 b158)
  exact u4x4 h.g6.c499 (neg2 b21) (neg2 b22) (neg2 b61) (neg2 b62)

theorem d10637 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b8 : ¬ v 8 := u11x0 (d10628 v h) (neg2 b17) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b6 : ¬ v 6 := u10x0 (d10634 v h) b8 (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b4 : v 4 := u3x2 h.g48.c6804 (neg2 b306) (neg2 b158)
  have b25 : v 25 := u4x2 (d8022 v h) b168 b204 b57
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  have b54 : ¬ v 54 := u18x0 (d10635 v h) (neg2 b62) b310 b282 b338 b366 b42 b18 (neg2 b12) (neg2 b4) (neg2 b59) b19 (neg2 b17) b235 (neg2 b240) b43 (neg2 b41) (neg2 b199)
  have b22 : v 22 := u5x0 h.g42.c5654 b38 (neg2 b176) b54 b235
  have b208 : ¬ v 208 := u7x0 (d10636 v h) (neg2 b22) b58 (neg2 b62) b57 (neg2 b267) (neg2 b158)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b61 : ¬ v 61 := u4x3 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b59)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  exact u5x5 h.g41.c5361 b29 b132 b45 b204 b61

theorem d10638 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 155 ∨ v 51 ∨ ¬ v 49 ∨ v 73 ∨ v 43 ∨ ¬ v 41 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b55 : v 55 := u5x3 h.g19.c2580 b51 b73 b74 b76
  exact u4x4 h.g8.c706 (neg2 b41) (neg2 b47) (neg2 b49) (neg2 b55)

theorem d10639 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 38 ∨ ¬ v 22 ∨ ¬ v 212 ∨ ¬ v 6 ∨ v 4 ∨ v 189 ∨ ¬ v 5 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b12 : ¬ v 12 := u4x1 h.g2.c212 (neg2 b6) (neg2 b19) (neg2 b22)
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  exact u10x10 (d10129 v h) b12 (neg2 b212) b336 b364 b11 b362 b334 b361 b333 b2

theorem d10640 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 311 ∨ v 367 ∨ v 339 ∨ v 20 ∨ v 51 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 73 ∨ ¬ v 240 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6839 (neg2 b168) b20
  have b366 : ¬ v 366 := u3x0 h.g54.c7303 (neg2 b168) b20
  have b338 : ¬ v 338 := u3x0 h.g51.c7071 (neg2 b168) b20
  exact u13x13 (d8944 v h) (neg2 b240) b310 b366 b338 b367 b339 b311 b51 b20 b365 b337 b309 b73

theorem d10641 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 51 ∨ ¬ v 36 ∨ ¬ v 267 ∨ v 189 ∨ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b19 : ¬ v 19 := u10x0 (d10639 v h) b38 (neg2 b22) (neg2 b212) (neg2 b6) b4 b189 (neg2 b5) b3 b2
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b168 : ¬ v 168 := u11x0 (d10640 v h) b311 b367 b339 b20 b51 b365 b337 b309 b73 (neg2 b240)
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b12 : ¬ v 12 := u10x3 (d10630 v h) b189 b38 b35 (neg2 b6) (neg2 b272) b43 (neg2 b5) b153 (neg2 b1)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b14 : v 14 := u3x2 h.g45.c6444 (neg2 b262) (neg2 b180)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b225 : v 225 := u5x4 h.g42.c5802 b13 b39 b153 b189
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b33 : v 33 := u5x0 h.g15.c1822 b37 b66 b39 b68
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  exact u4x4 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33) (neg2 b34)

theorem d10642 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 189 ∨ v 17 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b18 : v 18 := u8x0 (d10638 v h) b155 b51 (neg2 b49) b73 b43 (neg2 b41) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b307 : ¬ v 307 := u16x0 (d10641 v h) (neg2 b6) (neg2 b18) (neg2 b8) b51 (neg2 b36) (neg2 b267) b189 b17 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b208 : ¬ v 208 := u11x0 (d10619 v h) (neg2 b267) b230 b225 (neg2 b6) (neg2 b18) (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g40.c5203 b10 b122 b45 b53 b230

theorem d10643 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 189 ∨ v 17 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : ¬ v 4 := u4x0 h.g3.c261 (neg2 b8) (neg2 b34) (neg2 b36)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b6 : ¬ v 6 := u15x0 (d10642 v h) (neg2 b8) (neg2 b36) (neg2 b267) (neg2 b49) b189 b17 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10644 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 8 ∨ ¬ v 36 ∨ ¬ v 49 ∨ v 17 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b18 : v 18 := u8x0 (d10638 v h) b155 b51 (neg2 b49) b73 b43 (neg2 b41) b2
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b52 : ¬ v 52 := u4x3 h.g8.c703 (neg2 b41) (neg2 b44) (neg2 b49)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b127 : v 127 := u5x1 h.g39.c5023 b20 b163 b52 (neg2 b240)
  have b381 : ¬ v 381 := u3x0 h.g55.c7427 (neg2 b240) b52
  have b353 : ¬ v 353 := u3x0 h.g53.c7195 (neg2 b240) b52
  have b297 : ¬ v 297 := u3x0 h.g48.c6731 (neg2 b240) b52
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b376 : ¬ v 376 := u3x0 h.g55.c7385 (neg2 b127) b43
  have b348 : ¬ v 348 := u3x0 h.g52.c7153 (neg2 b127) b43
  have b295 : ¬ v 295 := u3x0 h.g47.c6714 (neg2 b127) b51
  have b351 : ¬ v 351 := u3x0 h.g53.c7178 (neg2 b127) b51
  have b379 : ¬ v 379 := u3x0 h.g55.c7410 (neg2 b127) b51
  have b50 : v 50 := u9x7 (d9019 v h) b379 b351 b17 b381 b297 b353 b51 b295
  have b230 : ¬ v 230 := u9x4 (d10215 v h) b42 b349 b377 b293 b348 b376 b292 (neg2 b102)
  have b54 : ¬ v 54 := u4x3 h.g5.c459 (neg2 b18) (neg2 b22) (neg2 b50)
  have b11 : ¬ v 11 := u7x0 (d9998 v h) (neg2 b6) (neg2 b41) b230 (neg2 b49) (neg2 b5) (neg2 b1)
  have b225 : v 225 := u5x4 h.g41.c5483 b11 b38 b153 b54
  have b62 : v 62 := u5x4 h.g41.c5485 b11 b38 b153 b54
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b58 : ¬ v 58 := u4x2 h.g5.c487 (neg2 b18) (neg2 b22) (neg2 b62)
  have b26 : ¬ v 26 := u4x1 h.g6.c561 (neg2 b25) (neg2 b49) (neg2 b50)
  exact u5x5 h.g36.c4539 b26 b132 (neg2 b158) b204 b58

theorem d10645 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 8 ∨ v 51 ∨ ¬ v 36 ∨ ¬ v 267 ∨ ¬ v 49 ∨ v 73 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b155 : v 155 := u8x1 (d10638 v h) b18 b51 (neg2 b49) b73 b43 (neg2 b41) b2
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  exact u3x3 h.g22.c3107 (neg2 b102) (neg2 b86) b42

theorem d10646 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 4 ∨ v 308 ∨ v 237 ∨ v 168 ∨ ¬ v 267 ∨ v 337 ∨ v 309 ∨ v 73 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b306 : ¬ v 306 := u10x0 (d10632 v h) (neg2 b6) b168 b43 (neg2 b5) (neg2 b34) b153 b132 b204 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b12 : ¬ v 12 := u4x1 h.g2.c207 (neg2 b4) (neg2 b18) (neg2 b22)
  have b19 : ¬ v 19 := u4x3 h.g2.c204 (neg2 b4) (neg2 b6) (neg2 b18)
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u2x0 h.g49.c6835 b176
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b338 : v 338 := u5x2 h.g52.c7091 (neg2 b75) b337 b339 b340
  have b239 : v 239 := u5x4 h.g32.c4020 (neg2 b240) b236 b237 b238
  have b180 : v 180 := u2x1 h.g51.c7067 (neg2 b338)
  have b76 : ¬ v 76 := u3x1 h.g32.c4015 (neg2 b239) b20
  have b14 : v 14 := u3x2 h.g45.c6444 (neg2 b262) (neg2 b180)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  exact u4x4 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34) (neg2 b39)

theorem d10647 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b17 : ¬ v 17 := u10x0 (d10637 v h) b235 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b189 : ¬ v 189 := u4x0 (d7996 v h) b17 b235 b163
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b8 : ¬ v 8 := u14x0 (d10643 v h) (neg2 b36) (neg2 b267) (neg2 b49) b189 b17 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b4 : v 4 := u13x0 (d10644 v h) b8 (neg2 b36) (neg2 b49) b17 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b18 : v 18 := u12x0 (d10645 v h) b8 b51 (neg2 b36) (neg2 b267) (neg2 b49) b73 (neg2 b240) b43 (neg2 b41) (neg2 b34) b2
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b6 : ¬ v 6 := u18x0 (d10646 v h) b20 (neg2 b18) (neg2 b4) b308 b237 b168 (neg2 b267) b337 b309 b73 b43 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b28 : ¬ v 28 := u4x1 h.g6.c513 (neg2 b26) (neg2 b34) (neg2 b36)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b111 : ¬ v 111 := u3x0 h.g22.c3179 (neg2 b75) b20
  have b239 : v 239 := u5x4 h.g32.c4020 (neg2 b240) b236 b237 b238
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b80 : ¬ v 80 := u3x1 h.g32.c4016 (neg2 b239) b28
  exact u2x2 h.g22.c3184 (neg2 b112) b80

theorem d10648 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 281 ∨ v 155 ∨ v 339 ∨ v 283 ∨ v 340 ∨ v 284 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b73 : ¬ v 73 := u5x0 h.g47.c6627 b281 b282 b283 b284
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b337 : v 337 := u5x1 h.g52.c7091 (neg2 b75) b338 b339 b340
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b144 : v 144 := u2x1 h.g51.c7059 (neg2 b337)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b13 : v 13 := u2x1 (d8052 v h) (neg2 b144)
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  exact u4x4 h.g1.c118 (neg2 b1) (neg2 b13) (neg2 b41) (neg2 b47)

theorem d10649 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 339 ∨ v 283 ∨ v 340 ∨ v 284 ∨ ¬ v 17 ∨ ¬ v 267 ∨ ¬ v 235 ∨ v 276 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inl z))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b284 : ¬ v 284 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b136 : ¬ v 136 := u8x0 (d10539 v h) b349 b377 b155 b43 (neg2 b41) (neg2 b235) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c32 (neg2 b1) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b18 : v 18 := u10x0 (d10648 v h) b281 b155 b339 b283 b340 b284 b43 (neg2 b41) (neg2 b1)
  have b37 : ¬ v 37 := u4x3 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b34)
  have b225 : v 225 := u5x4 h.g39.c5155 b9 b37 b153 (neg2 b208)
  have b61 : v 61 := u5x4 h.g40.c5175 b9 b37 b45 (neg2 b208)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b57 : ¬ v 57 := u4x2 h.g5.c480 (neg2 b17) (neg2 b21) (neg2 b61)
  have b58 : ¬ v 58 := u4x2 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b61)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b59 : v 59 := u5x0 (d9170 v h) b58 (neg2 b199) b57 (neg2 b158)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  exact u4x4 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59) (neg2 b61)

theorem d10650 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b235 : v 235 := u9x0 (d10647 v h) b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u7x5 (d9144 v h) (neg2 b235) b293 b321 b349 b377 b43
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b27 : v 27 := u5x0 h.g37.c4794 b132 b43 (neg2 b199) (neg2 b235)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b28 : ¬ v 28 := u4x3 h.g2.c238 (neg2 b6) (neg2 b8) (neg2 b27)
  have b344 : ¬ v 344 := u3x0 h.g52.c7120 (neg2 b240) b28
  have b4 : v 4 := u14x0 (d10649 v h) b339 b283 b340 b284 (neg2 b17) (neg2 b267) (neg2 b235) b276 b43 (neg2 b41) (neg2 b34) b3 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b168 : ¬ v 168 := u6x5 (d10074 v h) (neg2 b189) b25 b28 (neg2 b240) b7
  have b57 : v 57 := u4x3 (d8025 v h) b168 b25 (neg2 b189)
  have b343 : ¬ v 343 := u3x0 h.g52.c7109 (neg2 b189) b25
  have b60 : ¬ v 60 := u4x3 h.g4.c345 (neg2 b4) (neg2 b8) (neg2 b58)
  have b79 : ¬ v 79 := u5x0 h.g52.c7124 b341 b342 b343 b344
  exact u7x7 (d9184 v h) b79 b60 b78 (neg2 b57) b77 b7 (neg2 b1)

theorem d10651 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 59 ∨ ¬ v 57 ∨ v 155 ∨ v 73 ∨ v 43 ∨ ¬ v 41 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b57) (neg2 b63)

theorem d10652 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 208 ∨ v 155 ∨ ¬ v 36 ∨ v 17 ∨ v 127 ∨ ¬ v 6 ∨ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b57 : v 57 := u4x1 (d8001 v h) b49 b163 b17
  have b225 : ¬ v 225 := u4x0 (d8000 v h) b49 b163 b17
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b18 : v 18 := u8x0 (d10651 v h) b59 (neg2 b57) b155 b73 b43 (neg2 b41) b2
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b230 : v 230 := u11x2 (d10619 v h) (neg2 b208) (neg2 b267) b225 (neg2 b6) (neg2 b18) (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b52 : v 52 := u5x3 h.g39.c5023 b20 b127 b163 (neg2 b240)
  have b50 : v 50 := u4x0 (d9959 v h) (neg2 b230) b49 (neg2 b158)
  exact u4x4 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d10653 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 36 ∨ v 17 ∨ ¬ v 235 ∨ v 163 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b127 : ¬ v 127 := u7x5 (d9144 v h) (neg2 b235) b293 b321 b349 b377 b43
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b136 : ¬ v 136 := u8x0 (d10539 v h) b349 b377 b155 b43 (neg2 b41) (neg2 b235) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b49 : v 49 := u14x0 (d10652 v h) (neg2 b208) b155 (neg2 b36) b17 b127 (neg2 b6) b163 (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b8 : ¬ v 8 := u14x0 (d10643 v h) (neg2 b36) (neg2 b267) (neg2 b49) b189 b17 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  exact u13x13 (d10644 v h) b4 b8 (neg2 b36) (neg2 b49) b17 b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)

theorem d10654 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b235 : v 235 := u9x0 (d10647 v h) b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u5x0 h.g37.c4713 b122 b43 (neg2 b199) (neg2 b235)
  have b27 : v 27 := u5x0 h.g37.c4794 b132 b43 (neg2 b199) (neg2 b235)
  have b127 : ¬ v 127 := u7x5 (d9144 v h) (neg2 b235) b293 b321 b349 b377 b43
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b17 : ¬ v 17 := u9x0 (d10650 v h) b163 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b4 : v 4 := u13x0 (d10653 v h) (neg2 b36) b17 (neg2 b235) b163 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b26 : ¬ v 26 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b27)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b57 : v 57 := u4x3 (d8022 v h) b168 b204 b25
  have b59 : ¬ v 59 := u4x3 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b58)
  have b42 : ¬ v 42 := u4x1 h.g8.c729 (neg2 b41) (neg2 b57) (neg2 b58)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b18 : v 18 := u8x0 (d10651 v h) b59 (neg2 b57) b155 b73 b43 (neg2 b41) b2
  have b20 : v 20 := u18x1 (d10646 v h) (neg2 b6) (neg2 b18) (neg2 b4) b308 b237 b168 (neg2 b267) b337 b309 b73 b43 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d10655 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 35 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 163 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b292 : ¬ v 292 := u3x0 h.g47.c6689 (neg2 b127) b43
  have b20 : v 20 := u12x10 (d10172 v h) b19 b282 (neg2 b240) b310 b35 (neg2 b163) b283 b367 b311 b339 (neg2 b127)
  have b44 : v 44 := u6x4 (d8949 v h) (neg2 b240) (neg2 b199) (neg2 b127) b43 b292
  exact u4x4 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41) (neg2 b44)

theorem d10656 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 52 ∨ ¬ v 267 ∨ v 127 ∨ ¬ v 36 ∨ v 235 ∨ v 4 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 163 ∨ v 276 ∨ ¬ v 240 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b20 : v 20 := u5x0 h.g39.c5031 b127 (neg2 b168) b52 b235
  have b49 : v 49 := u4x3 (d9115 v h) b52 (neg2 b168) (neg2 b240)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b225 : ¬ v 225 := u7x5 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b163)
  have b208 : ¬ v 208 := u10x0 (d10604 v h) (neg2 b267) b4 (neg2 b36) b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g40.c5311 b21 (neg2 b136) b45 b53 b235

theorem d10657 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 168 ∨ v 189 ∨ v 18 ∨ v 235 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b127 : ¬ v 127 := u9x0 (d10655 v h) b35 b19 (neg2 b17) (neg2 b163) (neg2 b240) b43 (neg2 b41) (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u5x3 h.g35.c4459 b18 b127 (neg2 b158) b235
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b44 : ¬ v 44 := u14x1 (d10629 v h) (neg2 b307) b18 (neg2 b6) b168 (neg2 b17) b266 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b11 : ¬ v 11 := u10x0 (d10598 v h) (neg2 b212) b194 (neg2 b6) b18 (neg2 b17) b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b20 : v 20 := u5x0 h.g39.c5040 b127 b44 b52 b235
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  have b33 : ¬ v 33 := u4x2 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b36)
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  exact u7x7 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b225) (neg2 b163)

theorem d10658 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 18 ∨ v 235 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b127 : ¬ v 127 := u9x0 (d10655 v h) b35 b19 (neg2 b17) (neg2 b163) (neg2 b240) b43 (neg2 b41) (neg2 b199)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b168 : ¬ v 168 := u15x0 (d10656 v h) b52 (neg2 b267) b127 (neg2 b36) b235 b4 (neg2 b8) (neg2 b17) (neg2 b163) b276 (neg2 b240) (neg2 b41) b3 (neg2 b1)
  have b307 : ¬ v 307 := u13x0 (d10657 v h) b168 b189 b18 b235 (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b275 : ¬ v 275 := u16x0 (d10616 v h) b230 (neg2 b248) b4 (neg2 b36) b189 b225 (neg2 b6) (neg2 b8) (neg2 b17) b266 (neg2 b240) (neg2 b5) (neg2 b41) b3 (neg2 b1)
  have b136 : ¬ v 136 := u8x0 (d10608 v h) b230 (neg2 b6) b18 b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d10659 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 12 ∨ ¬ v 37 ∨ v 11 ∨ ¬ v 208 ∨ v 230 ∨ v 225 ∨ v 266 ∨ v 310 ∨ v 366 ∨ v 338 ∨ v 282 ∨ ¬ v 8 ∨ v 19 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 240 ∨ v 43 ∨ ¬ v 41 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b310 : ¬ v 310 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b127 : ¬ v 127 := u12x10 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) b51
  have b38 : v 38 := u5x1 h.g41.c5483 b11 b153 b54 b225
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b10 : ¬ v 10 := u4x0 h.g3.c275 (neg2 b12) (neg2 b37) (neg2 b38)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b45 : v 45 := u5x2 h.g40.c5200 b10 b122 (neg2 b208) b230
  have b21 : v 21 := u3x2 h.g45.c6483 (neg2 b267) (neg2 b208)
  exact u4x4 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d10660 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 235 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b189 : v 189 := u12x0 (d10658 v h) b18 b235 b4 (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b136 : ¬ v 136 := u8x0 (d10608 v h) b230 (neg2 b6) b18 b266 (neg2 b5) (neg2 b41) (neg2 b1)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b9 : ¬ v 9 := u7x0 (d9864 v h) (neg2 b208) (neg2 b41) b230 (neg2 b6) (neg2 b5) (neg2 b1)
  have b11 : ¬ v 11 := u7x0 (d10065 v h) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)
  have b37 : v 37 := u5x1 h.g39.c5155 b9 b153 (neg2 b208) b225
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b52 : ¬ v 52 := u21x0 (d10659 v h) (neg2 b12) (neg2 b37) b11 (neg2 b208) b230 b225 b266 b310 b366 b338 b282 (neg2 b8) b19 (neg2 b17) (neg2 b6) (neg2 b240) b43 (neg2 b41) b153 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4915 b7 b153 b52 (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b267 : ¬ v 267 := u10x1 (d10604 v h) (neg2 b208) b4 (neg2 b36) b225 (neg2 b8) (neg2 b17) (neg2 b41) b3 (neg2 b1)
  have b127 : ¬ v 127 := u9x0 (d10655 v h) b35 b19 (neg2 b17) (neg2 b163) (neg2 b240) b43 (neg2 b41) (neg2 b199)
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  exact u2x2 h.g45.c6463 (neg2 b265) b127

theorem d10661 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 18 ∨ v 235 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 271 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b225 : ¬ v 225 := u7x5 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b163)
  have b266 : v 266 := u15x7 (d10618 v h) b189 b225 (neg2 b6) (neg2 b18) (neg2 b8) (neg2 b17) b235 (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 (neg2 b1)
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d10662 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 12 ∨ v 11 ∨ v 225 ∨ ¬ v 248 ∨ v 374 ∨ v 346 ∨ v 318 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : v 248 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b52 : v 52 := u5x3 h.g38.c4915 b7 b36 b153 (neg2 b240)
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g4.c328 (neg2 b8) (neg2 b12) (neg2 b52)
  have b30 : v 30 := u5x0 h.g42.c5667 b132 b168 b204 (neg2 b248)
  have b127 : ¬ v 127 := u12x10 (d9104 v h) (neg2 b199) b43 (neg2 b41) (neg2 b240) b310 b282 b338 b366 b19 (neg2 b17) b51
  have b38 : v 38 := u5x1 h.g41.c5483 b11 b153 b54 b225
  have b26 : ¬ v 26 := u4x0 h.g6.c515 (neg2 b30) (neg2 b34) (neg2 b38)
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b34) (neg2 b38)
  have b78 : ¬ v 78 := u3x1 h.g22.c3105 (neg2 b102) b26
  have b46 : v 46 := u5x2 h.g42.c5610 b22 b127 b54 (neg2 b248)
  have b44 : ¬ v 44 := u4x2 h.g3.c300 (neg2 b8) (neg2 b12) (neg2 b46)
  exact u9x9 (d10152 v h) (neg2 b41) b78 b44 (neg2 b46) (neg2 b38) (neg2 b30) b114 b7 (neg2 b1)

theorem d10663 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u11x0 (d10660 v h) b235 b4 (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b189 : v 189 := u14x0 (d10661 v h) (neg2 b18) b235 (neg2 b8) (neg2 b17) (neg2 b163) (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b271 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b11 : ¬ v 11 := u12x0 (d10621 v h) (neg2 b248) b362 b334 b363 b335 (neg2 b6) b42 (neg2 b5) (neg2 b41) b3 (neg2 b1)
  have b12 : v 12 := u10x0 (d9934 v h) b335 b363 (neg2 b248) b11 b362 b334 b361 b333 b2
  have b36 : v 36 := u17x0 (d10662 v h) (neg2 b12) b11 b225 (neg2 b248) b374 b346 b318 (neg2 b18) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b347 : ¬ v 347 := u3x0 h.g52.c7147 (neg2 b248) b38
  have b375 : ¬ v 375 := u3x0 h.g55.c7379 (neg2 b248) b38
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10664 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 h.g0.c30 (neg2 b1) (neg2 b5) (neg2 b17)
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b235 : v 235 := u10x0 (d10663 v h) b4 (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b27 : v 27 := u5x0 h.g37.c4785 b132 (neg2 b163) (neg2 b199) (neg2 b235)
  have b127 : ¬ v 127 := u7x5 (d9144 v h) (neg2 b235) b293 b321 b349 b377 b43
  have b284 : ¬ v 284 := u3x0 h.g47.c6622 (neg2 b235) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u14x6 (d10649 v h) b4 b339 b283 b340 b284 (neg2 b17) (neg2 b235) b276 b43 (neg2 b41) (neg2 b34) b3 (neg2 b1)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b18 : v 18 := u10x0 (d10486 v h) b283 b367 b339 b368 b340 b284 b19 b267 b2
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  exact u9x9 (d10403 v h) (neg2 b20) (neg2 b34) (neg2 b240) b25 (neg2 b18) (neg2 b26) (neg2 b168) b153 b7

theorem d10665 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b8 : v 8 := u10x1 (d10634 v h) (neg2 b6) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b4 : v 4 := u9x0 (d10664 v h) (neg2 b17) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b291 : ¬ v 291 := u3x0 h.g47.c6681 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b290 : ¬ v 290 := u3x0 h.g47.c6672 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b317 : ¬ v 317 := u3x0 h.g49.c6896 (neg2 b163) b35
  have b345 : ¬ v 345 := u3x0 h.g52.c7128 (neg2 b163) b35
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b289 : ¬ v 289 := u3x0 h.g47.c6664 (neg2 b163) b35
  have b82 : ¬ v 82 := u4x0 h.g50.c6917 b317 b318 b319
  have b83 : ¬ v 83 := u4x0 h.g52.c7149 b345 b346 b347
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  exact u4x4 h.g15.c1761 b81 b82 b83 b84

theorem d10666 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 8 ∨ v 4 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b47 : v 47 := u5x3 h.g18.c2256 b43 b73 b74 (neg2 b88)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b42 : ¬ v 42 := u4x2 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b47)
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : v 230 := u7x4 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 (neg2 b5) (neg2 b1)
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d10667 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 18 ∨ v 17 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 271 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b168 : v 168 := u11x7 (d10193 v h) b36 (neg2 b163) (neg2 b34) b3 b307 b7 (neg2 b5) (neg2 b18) b267 (neg2 b1)
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b20 : v 20 := u3x2 h.g45.c6474 (neg2 b266) (neg2 b168)
  have b26 : v 26 := u3x2 h.g45.c6506 (neg2 b270) (neg2 b158)
  have b27 : v 27 := u3x2 h.g45.c6507 (neg2 b270) (neg2 b163)
  have b25 : v 25 := u9x3 (d10403 v h) (neg2 b20) (neg2 b34) (neg2 b240) (neg2 b18) (neg2 b26) (neg2 b168) b153 b7
  exact u4x4 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25) (neg2 b27)

theorem d10668 (v : Nat → Prop) (h : Inputs v) : v 267 ∨ v 20 ∨ v 265 ∨ v 269 ∨ v 271 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : ¬ v 267 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u3x1 h.g45.c6474 (neg2 b266) b20
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d10669 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 189 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 4 ∨ v 17 ∨ ¬ v 163 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b49 : ¬ v 49 := u14x3 (d10643 v h) (neg2 b8) (neg2 b36) (neg2 b267) b189 b17 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b52 : v 52 := u4x0 (d9115 v h) (neg2 b168) (neg2 b240) b49
  have b225 : ¬ v 225 := u6x0 (d9872 v h) (neg2 b8) (neg2 b168) (neg2 b6) (neg2 b163) b49
  have b50 : ¬ v 50 := u4x2 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b52)
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b307 : ¬ v 307 := u16x0 (d10641 v h) (neg2 b6) (neg2 b18) (neg2 b8) b51 (neg2 b36) (neg2 b267) b189 b17 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b208 : ¬ v 208 := u11x0 (d10619 v h) (neg2 b267) b230 b225 (neg2 b6) (neg2 b18) (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : v 53 := u5x3 h.g40.c5230 b10 (neg2 b136) b45 b230
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  exact u5x5 h.g41.c5529 b12 b122 b46 b54 (neg2 b248)

theorem d10670 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 168 ∨ v 49 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b33 : v 33 := u7x1 (d10157 v h) b35 b318 b346 b374 (neg2 b225) (neg2 b163)
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b26 : ¬ v 26 := u4x1 h.g6.c505 (neg2 b25) (neg2 b33) (neg2 b34)
  have b51 : v 51 := u9x8 (d9000 v h) (neg2 b163) b379 b351 b323 b89 b381 b325 b353
  have b59 : v 59 := u5x4 h.g37.c4786 b27 b132 (neg2 b163) (neg2 b199)
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  exact u4x4 h.g9.c764 (neg2 b50) (neg2 b51) (neg2 b58) (neg2 b59)

theorem d10671 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 35 ∨ v 365 ∨ v 337 ∨ v 309 ∨ v 281 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  exact u15x15 (d10170 v h) (neg2 b240) b366 b338 b282 b365 b337 b309 b281 b310 b35 b283 b367 b311 b339 b20

theorem d10672 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 189 ∨ ¬ v 19 ∨ ¬ v 267 ∨ ¬ v 18 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b212 : v 212 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  exact u10x10 (d10639 v h) (neg2 b19) b38 (neg2 b22) (neg2 b212) (neg2 b6) b4 b189 (neg2 b5) b3 b2

theorem d10673 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 8 ∨ v 4 ∨ v 17 ∨ ¬ v 163 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b19 : v 19 := u10x0 (d10671 v h) b20 b35 b365 b337 b309 b281 (neg2 b163) (neg2 b240) (neg2 b199)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b49 : ¬ v 49 := u14x3 (d10643 v h) (neg2 b8) (neg2 b36) (neg2 b267) b189 b17 b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b168 : ¬ v 168 := u16x0 (d10669 v h) b189 (neg2 b36) (neg2 b18) (neg2 b8) b4 b17 (neg2 b163) b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b225 : ¬ v 225 := u10x0 (d10670 v h) b168 b49 b35 (neg2 b163) (neg2 b5) (neg2 b34) b132 b204 (neg2 b1)
  have b212 : ¬ v 212 := u11x0 (d10672 v h) b189 (neg2 b19) (neg2 b267) (neg2 b18) b4 (neg2 b6) (neg2 b5) (neg2 b34) b3 b2
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b208 : ¬ v 208 := u11x0 (d10619 v h) (neg2 b267) b230 b225 (neg2 b6) (neg2 b18) (neg2 b5) (neg2 b41) (neg2 b34) b153 (neg2 b1)
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b33 : v 33 := u9x3 (d10626 v h) (neg2 b9) b168 b35 (neg2 b5) (neg2 b41) b132 b204 (neg2 b1)
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  have b42 : ¬ v 42 := u4x3 h.g7.c617 (neg2 b33) (neg2 b34) (neg2 b41)
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b11 : ¬ v 11 := u12x0 (d10621 v h) (neg2 b248) b362 b334 b363 b335 (neg2 b6) b42 (neg2 b5) (neg2 b41) b3 (neg2 b1)
  exact u12x12 (d10617 v h) b11 b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2

theorem d10674 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u8x0 (d10665 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b18 : v 18 := u12x0 (d10666 v h) (neg2 b8) b4 b17 (neg2 b6) (neg2 b240) (neg2 b5) (neg2 b41) (neg2 b34) b153 b7 (neg2 b1)
  have b36 : v 36 := u11x0 (d10667 v h) (neg2 b18) b17 (neg2 b163) (neg2 b240) (neg2 b5) (neg2 b34) b3 b7 b271 (neg2 b1)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b189 : v 189 := u15x0 (d10673 v h) (neg2 b36) (neg2 b18) (neg2 b8) b4 b17 (neg2 b163) b276 (neg2 b5) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  exact u3x3 h.g45.c6480 (neg2 b267) (neg2 b189) b17

theorem d10675 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 113 ∨ v 42 ∨ v 194 ∨ v 155 ∨ v 227 ∨ v 17 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b76 : ¬ v 76 := u3x1 h.g23.c3220 (neg2 b116) b17
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b13 : ¬ v 13 := u4x1 h.g1.c118 (neg2 b1) (neg2 b41) (neg2 b47)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b11 : v 11 := u4x2 (d7868 v h) b72 b13 b2
  exact u7x7 (d10065 v h) (neg2 b11) (neg2 b41) (neg2 b6) b194 b230 (neg2 b5) (neg2 b1)

theorem d10676 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : ¬ v 17 := u8x0 (d10665 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b8 : ¬ v 8 := u9x0 (d10674 v h) b4 (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b18 : v 18 := u12x0 (d10675 v h) b113 b42 b194 b155 b227 b17 (neg2 b6) (neg2 b5) (neg2 b41) b3 (neg2 b1)
  have b19 : ¬ v 19 := u11x2 (d10672 v h) (neg2 b212) b189 (neg2 b267) (neg2 b18) b4 (neg2 b6) (neg2 b5) (neg2 b34) b3 b2
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b340 : ¬ v 340 := u3x0 h.g51.c7087 (neg2 b240) b20
  have b368 : ¬ v 368 := u3x0 h.g54.c7319 (neg2 b240) b20
  have b312 : ¬ v 312 := u3x0 h.g49.c6855 (neg2 b240) b20
  have b76 : ¬ v 76 := u5x0 h.g54.c7323 b365 b366 b367 b368
  have b74 : ¬ v 74 := u5x0 h.g49.c6859 b309 b310 b311 b312
  have b75 : ¬ v 75 := u5x0 h.g52.c7091 b337 b338 b339 b340
  exact u4x4 h.g12.c1273 b73 b74 b75 b76

theorem d10677 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 17 ∨ ¬ v 163 ∨ ¬ v 240 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 271 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b18 : ¬ v 18 := u11x1 (d10667 v h) b36 b17 (neg2 b163) (neg2 b240) (neg2 b5) (neg2 b34) b3 b7 b271 (neg2 b1)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d10678 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 189 ∨ ¬ v 307 ∨ v 168 ∨ ¬ v 4 ∨ ¬ v 163 ∨ v 276 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : v 307 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b225 : ¬ v 225 := u7x5 (d10157 v h) b35 b33 b318 b346 b374 (neg2 b163)
  have b9 : ¬ v 9 := u9x0 (d10626 v h) b168 b35 b33 (neg2 b5) (neg2 b41) b132 b204 (neg2 b1)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b275 : v 275 := u4x1 (d8060 v h) b273 b276 b274
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d10679 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b240 : v 240 := u6x0 (d10597 v h) b43 (neg2 b5) b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b163 : v 163 := u8x0 (d10654 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b17 : ¬ v 17 := u8x0 (d10665 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b4 : v 4 := u8x0 (d10676 v h) (neg2 b5) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b36 : v 36 := u10x0 (d10677 v h) b17 (neg2 b163) (neg2 b240) (neg2 b5) (neg2 b34) b3 b7 b271 (neg2 b1)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b306 : ¬ v 306 := u10x0 (d10632 v h) (neg2 b6) b168 b43 (neg2 b5) (neg2 b34) b153 b132 b204 (neg2 b1)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b33 : v 33 := u14x0 (d10678 v h) b189 (neg2 b307) b168 (neg2 b4) (neg2 b163) b276 (neg2 b5) (neg2 b41) (neg2 b34) b153 b132 b204 (neg2 b1)
  have b44 : ¬ v 44 := u4x3 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41)
  have b194 : v 194 := u5x3 h.g38.c4954 b8 b122 b44 (neg2 b240)
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b20 : v 20 := u18x1 (d10646 v h) (neg2 b6) (neg2 b18) (neg2 b4) b308 b237 b168 (neg2 b267) b337 b309 b73 b43 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d10680 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 36 ∨ v 4 ∨ ¬ v 267 ∨ v 306 ∨ ¬ v 8 ∨ ¬ v 17 ∨ v 5 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b60 : v 60 := u5x4 h.g38.c4910 b7 b36 b153 b189
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b59 : ¬ v 59 := u4x2 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b60)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  exact u12x12 (d10241 v h) b11 (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2

theorem d10681 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 35 ∨ v 155 ∨ v 5 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b74 : ¬ v 74 := u3x1 h.g22.c3104 (neg2 b102) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d10682 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 27 ∨ ¬ v 43 ∨ ¬ v 35 ∨ v 155 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 41 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b113 : ¬ v 113 := u2x0 h.g23.c3193 b81
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b18 : v 18 := u8x0 (d10681 v h) (neg2 b6) b33 (neg2 b35) b155 b5 b3 b2
  have b25 : ¬ v 25 := u4x2 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b26)
  have b78 : v 78 := u8x0 (d9229 v h) b114 b44 b113 (neg2 b41) b25 b7 (neg2 b1)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3748 (neg2 b198) (neg2 b68) b5

theorem d10683 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 155 ∨ v 240 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b43 : v 43 := u7x3 (d10084 v h) b204 (neg2 b35) (neg2 b34) b240 b132 (neg2 b158)
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b6 : ¬ v 6 := u13x0 (d10682 v h) b27 (neg2 b43) (neg2 b35) b155 (neg2 b8) (neg2 b26) (neg2 b17) b5 (neg2 b41) b3 b7 (neg2 b1)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d10684 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 267 ∨ v 240 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b35 : ¬ v 35 := u10x0 (d10683 v h) b155 b240 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b36 : v 36 := u11x1 (d10680 v h) b189 b4 (neg2 b267) b306 (neg2 b8) (neg2 b17) b5 b3 b7 (neg2 b1)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b62 : ¬ v 62 := u4x3 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d10685 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ v 240 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b43 : v 43 := u5x2 h.g37.c4793 b27 b132 (neg2 b199) b240
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b57 : ¬ v 57 := u4x2 h.g8.c730 (neg2 b41) (neg2 b43) (neg2 b59)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b189 : v 189 := u5x3 h.g38.c4928 b7 b36 b44 b60
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d10686 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 240 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b43 : v 43 := u7x3 (d10084 v h) b204 (neg2 b35) (neg2 b34) b240 b132 (neg2 b158)
  have b155 : v 155 := u10x1 (d10683 v h) (neg2 b35) b240 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  exact u3x3 h.g22.c3107 (neg2 b102) (neg2 b86) b42

theorem d10687 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b35 : ¬ v 35 := u9x0 (d10686 v h) b240 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b6 : v 6 := u3x2 h.g48.c6813 (neg2 b307) (neg2 b199)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b4 : ¬ v 4 := u11x1 (d10685 v h) (neg2 b6) (neg2 b8) (neg2 b26) b240 b5 (neg2 b41) (neg2 b34) b153 b7 (neg2 b1)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b267 : ¬ v 267 := u10x1 (d10684 v h) b4 b240 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4919 b7 (neg2 b168) b189 b60
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  exact u4x4 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b34) (neg2 b36)

theorem d10688 (v : Nat → Prop) (h : Inputs v) : v 235 ∨ v 163 ∨ ¬ v 52 ∨ ¬ v 189 ∨ v 36 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 4 ∨ ¬ v 136 ∨ ¬ v 240 ∨ ¬ v 17 ∨ v 127 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : ¬ v 235 := fun z => rejected (Or.inl z)
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b290 : ¬ v 290 := u2x0 h.g47.c6669 b208
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b291 : ¬ v 291 := u3x0 h.g47.c6681 (neg2 b240) b36
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b53 : v 53 := u5x3 h.g40.c5311 b21 (neg2 b136) b45 b235
  have b10 : ¬ v 10 := u4x1 h.g3.c327 (neg2 b8) (neg2 b52) (neg2 b53)
  have b172 : ¬ v 172 := u3x1 h.g45.c6442 (neg2 b262) b10
  have b244 : ¬ v 244 := u3x1 h.g48.c6823 (neg2 b308) b10
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  have b286 : ¬ v 286 := u2x0 h.g47.c6636 b172
  have b289 : ¬ v 289 := u2x0 h.g47.c6661 b172
  have b288 : ¬ v 288 := u2x0 h.g47.c6652 b244
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b81 : ¬ v 81 := u4x0 h.g47.c6685 b289 b290 b291
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b30 : v 30 := u5x0 h.g42.c5667 b132 b168 b204 (neg2 b248)
  have b11 : v 11 := u22x0 (d10620 v h) b288 b286 (neg2 b194) (neg2 b30) (neg2 b52) b36 (neg2 b248) b362 b334 b363 b335 b225 (neg2 b6) (neg2 b18) (neg2 b8) b235 b163 (neg2 b240) (neg2 b34) b3 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53)
  exact u5x5 h.g42.c5610 b22 b127 b46 b54 (neg2 b248)

theorem d10689 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 235 ∨ v 155 ∨ v 348 ∨ v 376 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b349 : ¬ v 349 := u3x0 h.g52.c7161 (neg2 b199) b43
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  exact u8x8 (d10452 v h) b43 b349 b377 b155 b348 b376 (neg2 b235) b2

theorem d10690 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 35 ∨ v 51 ∨ v 319 ∨ v 375 ∨ v 347 ∨ ¬ v 189 ∨ v 36 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 136 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b319 : ¬ v 319 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b348 : ¬ v 348 := u3x0 h.g52.c7155 (neg2 b136) b45
  have b376 : ¬ v 376 := u3x0 h.g55.c7387 (neg2 b136) b45
  have b43 : v 43 := u6x0 (d10689 v h) (neg2 b235) b155 b348 b376 (neg2 b1)
  have b33 : ¬ v 33 := u4x0 h.g7.c618 (neg2 b35) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b318 : ¬ v 318 := u3x0 h.g49.c6902 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b168 : ¬ v 168 := u9x0 (d8894 v h) b374 b346 b318 b81 b375 b347 b319 b36
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b30 : v 30 := u5x0 h.g42.c5667 b132 b168 b204 (neg2 b248)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c548 (neg2 b27) (neg2 b30) (neg2 b43)
  exact u9x9 (d9154 v h) b12 b46 (neg2 b248) b363 b335 b362 b334 b3 b42

theorem d10691 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 160 ∨ ¬ v 194 ∨ ¬ v 163 ∨ v 51 ∨ v 191 ∨ v 5 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : ¬ v 51 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b191 : ¬ v 191 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b161 : ¬ v 161 := u3x0 h.g26.c3508 (neg2 b67) b5
  have b192 : ¬ v 192 := u3x0 h.g28.c3707 (neg2 b67) b2
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b92 : ¬ v 92 := u3x1 h.g26.c3521 (neg2 b162) b51
  exact u2x2 h.g28.c3714 (neg2 b193) b92

theorem d10692 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 6 ∨ ¬ v 8 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b240 : v 240 := u8x0 (d10687 v h) (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b347 : ¬ v 347 := u3x0 h.g52.c7145 (neg2 b240) b36
  have b375 : ¬ v 375 := u3x0 h.g55.c7377 (neg2 b240) b36
  have b319 : ¬ v 319 := u3x0 h.g50.c6913 (neg2 b240) b36
  have b52 : v 52 := u5x3 h.g38.c4915 b7 b36 b153 (neg2 b240)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b51 : ¬ v 51 := u4x2 h.g3.c322 (neg2 b6) (neg2 b8) (neg2 b52)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b235 : ¬ v 235 := u17x0 (d10690 v h) (neg2 b35) b51 b319 b375 b347 (neg2 b189) b36 (neg2 b6) b4 (neg2 b136) (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b53 : v 53 := u5x3 h.g40.c5311 b21 (neg2 b136) b45 b235
  have b163 : v 163 := u18x1 (d10688 v h) b235 (neg2 b52) (neg2 b189) b36 (neg2 b6) (neg2 b8) b4 (neg2 b136) (neg2 b240) (neg2 b17) b127 (neg2 b41) (neg2 b34) b3 b132 b204 (neg2 b1)
  have b10 : ¬ v 10 := u4x1 h.g3.c327 (neg2 b8) (neg2 b52) (neg2 b53)
  have b194 : v 194 := u5x3 h.g40.c5224 b10 (neg2 b136) b45 b230
  have b18 : v 18 := u5x0 h.g35.c4459 b127 (neg2 b158) (neg2 b194) b235
  have b33 : ¬ v 33 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b67 : ¬ v 67 := u8x0 (d10691 v h) b160 (neg2 b194) (neg2 b163) b51 b191 b5 b2
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b193 : ¬ v 193 := u3x0 h.g28.c3715 (neg2 b68) b2
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b192 : v 192 := u5x3 h.g28.c3722 (neg2 b194) b190 b191 b193
  have b91 : ¬ v 91 := u3x1 h.g26.c3513 (neg2 b161) b51
  exact u2x2 h.g28.c3706 (neg2 b192) b91

theorem d10693 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ v 4 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b240 : v 240 := u8x0 (d10687 v h) (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b36 : v 36 := u11x0 (d10692 v h) (neg2 b6) (neg2 b8) b4 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b35 : ¬ v 35 := u4x2 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b36)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b53 : v 53 := u5x3 h.g40.c5311 b21 (neg2 b136) b45 b235
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b49 : ¬ v 49 := u4x2 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b53)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b379 : ¬ v 379 := u2x0 (d8086 v h) b49
  have b50 : v 50 := u4x0 (d10029 v h) (neg2 b225) b49 b2
  have b381 : ¬ v 381 := u3x0 h.g55.c7424 (neg2 b225) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b168 : ¬ v 168 := u9x0 (d8882 v h) b379 b351 b323 b89 b381 b325 b353 b52
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b51 : ¬ v 51 := u4x0 h.g9.c771 (neg2 b53) (neg2 b59) (neg2 b61)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b163 : ¬ v 163 := u9x0 (d9000 v h) b379 b351 b323 b89 b381 b325 b353 b51
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b20 : v 20 := u5x0 h.g39.c5023 b127 b163 b52 (neg2 b240)
  exact u4x4 h.g2.c216 (neg2 b8) (neg2 b12) (neg2 b20) (neg2 b22)

theorem d10694 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 4 ∨ v 45 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : v 46 := u5x2 h.g17.c2240 b42 b45 b71 b72
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d10695 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ ¬ v 12 ∨ v 11 ∨ v 189 ∨ ¬ v 6 ∨ v 5 ∨ v 153 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : ¬ v 225 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g3.c268 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d10696 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b240 : v 240 := u8x0 (d10687 v h) (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : v 6 := u9x0 (d10694 v h) b4 b45 (neg2 b17) b5 (neg2 b41) (neg2 b34) b3 (neg2 b1)
  have b8 : ¬ v 8 := u10x1 (d10693 v h) (neg2 b6) b4 (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b336 : ¬ v 336 := u3x0 h.g51.c7054 (neg2 b240) b8
  have b364 : ¬ v 364 := u3x0 h.g54.c7286 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b225 : v 225 := u8x0 (d10695 v h) (neg2 b12) b11 b189 (neg2 b6) b5 b153 (neg2 b199)
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b29 : ¬ v 29 := u4x3 h.g0.c60 (neg2 b1) (neg2 b9) (neg2 b25)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b61 : v 61 := u5x4 h.g41.c5343 b29 b132 b168 b204
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b57 : ¬ v 57 := u4x2 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b61)
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b58 : v 58 := u5x1 (d9170 v h) b59 (neg2 b199) b57 (neg2 b158)
  have b35 : v 35 := u5x1 h.g36.c4669 b5 b153 (neg2 b199) b59
  have b18 : ¬ v 18 := u4x0 h.g5.c487 (neg2 b22) (neg2 b58) (neg2 b62)
  exact u8x8 (d10681 v h) b18 (neg2 b6) b33 (neg2 b35) b155 b5 b3 b2

theorem d10697 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 50 ∨ v 45 ∨ v 21 ∨ ¬ v 136 ∨ v 5 ∨ v 153 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b53 : v 53 := u5x3 h.g40.c5311 b21 (neg2 b136) b45 b235
  have b49 : v 49 := u4x2 (d10029 v h) b50 (neg2 b225) b2
  exact u4x4 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49) (neg2 b53)

theorem d10698 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 6 ∨ v 50 ∨ v 21 ∨ ¬ v 136 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b352 : ¬ v 352 := u3x0 h.g53.c7185 (neg2 b158) b50
  have b380 : ¬ v 380 := u3x0 h.g55.c7417 (neg2 b158) b50
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b235 : v 235 := u5x4 h.g40.c5293 b21 (neg2 b136) b163 b53
  have b351 : ¬ v 351 := u3x0 h.g53.c7180 (neg2 b136) b53
  have b379 : ¬ v 379 := u3x0 h.g55.c7412 (neg2 b136) b53
  have b43 : v 43 := u5x2 h.g37.c4713 b6 b122 (neg2 b199) (neg2 b235)
  have b51 : v 51 := u9x0 (d9731 v h) b379 b351 b352 b380 b50 (neg2 b199) (neg2 b235) b5
  exact u4x4 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49) (neg2 b51)

theorem d10699 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 4 ∨ ¬ v 136 ∨ ¬ v 17 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b90 : ¬ v 90 := u3x1 h.g22.c3108 (neg2 b102) b50
  have b196 : ¬ v 196 := u2x0 h.g28.c3731 b90
  have b35 : v 35 := u8x0 (d10697 v h) b50 b45 b21 (neg2 b136) b5 b153 (neg2 b1)
  have b6 : ¬ v 6 := u4x1 h.g3.c260 (neg2 b4) (neg2 b34) (neg2 b35)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b49 : ¬ v 49 := u8x0 (d10698 v h) b6 b50 b21 (neg2 b136) b5 (neg2 b41) (neg2 b1)
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b54 : v 54 := u5x2 h.g19.c2512 b50 b69 b71 (neg2 b92)
  have b53 : v 53 := u5x1 h.g19.c2467 b49 b66 b67 (neg2 b92)
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u4x4 h.g2.c163 (neg2 b9) (neg2 b11) (neg2 b53) (neg2 b54)

theorem d10700 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 50 ∨ ¬ v 4 ∨ ¬ v 240 ∨ ¬ v 34 ∨ v 153 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b52 : ¬ v 52 := u4x3 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50)
  exact u5x5 h.g38.c4915 b7 b36 b153 b52 (neg2 b240)

theorem d10701 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 67 ∨ v 168 ∨ ¬ v 50 ∨ ¬ v 4 ∨ v 45 ∨ v 21 ∨ ¬ v 136 ∨ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : v 136 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b53 : v 53 := u5x3 h.g40.c5311 b21 (neg2 b136) b45 b235
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b37 : ¬ v 37 := u4x1 h.g7.c654 (neg2 b34) (neg2 b50) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c318 (neg2 b4) (neg2 b50) (neg2 b53)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b16 : v 16 := u5x4 h.g10.c1095 b3 b10 (neg2 b70) b67
  exact u4x4 h.g3.c265 (neg2 b4) (neg2 b16) (neg2 b34) (neg2 b40)

theorem d10702 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 113 ∨ v 375 ∨ v 373 ∨ ¬ v 107 ∨ v 114 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b84 : ¬ v 84 := u4x0 h.g55.c7381 b373 b374 b375
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10703 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 12 ∨ v 6 ∨ v 67 ∨ ¬ v 9 ∨ v 5 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b198 : v 198 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  exact u4x4 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10) (neg2 b12)

theorem d10704 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b240 : v 240 := u8x0 (d10687 v h) (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g1.c116 (neg2 b1) (neg2 b9) (neg2 b41)
  have b4 : v 4 := u8x0 (d10696 v h) (neg2 b17) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b50 : v 50 := u9x0 (d10699 v h) (neg2 b4) (neg2 b136) (neg2 b17) b5 (neg2 b41) (neg2 b34) b3 (neg2 b1)
  have b8 : ¬ v 8 := u7x0 (d10700 v h) (neg2 b50) (neg2 b4) (neg2 b240) (neg2 b34) b153 b7
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b6 : ¬ v 6 := u14x0 (d10701 v h) b67 b168 (neg2 b50) (neg2 b4) b45 b21 (neg2 b136) b5 (neg2 b34) b3 b132 b204 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b198 : ¬ v 198 := u8x0 (d10703 v h) (neg2 b12) b6 b67 (neg2 b9) b5 b3 b2
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b35 : ¬ v 35 := u4x1 h.g7.c652 (neg2 b34) (neg2 b50) (neg2 b51)
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  exact u3x3 (d8738 v h) b35 b5 (neg2 b19)

theorem d10705 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 311 ∨ v 367 ∨ v 339 ∨ ¬ v 225 ∨ v 17 ∨ v 5 ∨ ¬ v 158 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b311 : ¬ v 311 := fun z => rejected (Or.inr (Or.inl z))
  have b367 : ¬ v 367 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b366 : ¬ v 366 := u3x0 h.g54.c7301 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b310 : ¬ v 310 := u3x0 h.g49.c6837 (neg2 b158) b18
  exact u9x9 (d9310 v h) (neg2 b225) b311 b367 b339 b310 b366 b338 b17 b5

theorem d10706 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 240 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 306 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b240 : ¬ v 240 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b19 : ¬ v 19 := u4x3 (d8710 v h) b17 b35 b5
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b340 : ¬ v 340 := u3x0 h.g51.c7084 (neg2 b225) b17
  have b368 : ¬ v 368 := u3x0 h.g54.c7316 (neg2 b225) b17
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b163 : ¬ v 163 := u9x0 (d9727 v h) b189 (neg2 b262) (neg2 b199) (neg2 b168) b17 b7 (neg2 b59) b5
  have b36 : v 36 := u5x1 h.g38.c4919 b7 (neg2 b168) b189 b60
  have b22 : v 22 := u5x0 h.g42.c5588 b127 b163 (neg2 b212) b235
  have b18 : v 18 := u8x0 (d10705 v h) b311 b367 b339 (neg2 b225) b17 b5 (neg2 b158)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b30 : ¬ v 30 := u4x3 h.g4.c375 (neg2 b18) (neg2 b22) (neg2 b26)
  have b11 : v 11 := u9x3 (d9304 v h) b20 b368 b340 b367 b339 b17 (neg2 b168) b5
  have b46 : v 46 := u5x2 h.g42.c5684 b30 b132 b204 b240
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d10707 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b35 : v 35 := u11x0 (d10706 v h) b240 (neg2 b8) (neg2 b6) b306 (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b43 : v 43 := u7x3 (d10084 v h) b204 (neg2 b35) (neg2 b34) b240 b132 (neg2 b158)
  have b27 : ¬ v 27 := u4x1 h.g6.c512 (neg2 b26) (neg2 b34) (neg2 b35)
  have b163 : ¬ v 163 := u5x3 (d10555 v h) (neg2 b270) (neg2 b34) (neg2 b35) (neg2 b158)
  have b315 : ¬ v 315 := u3x0 h.g49.c6879 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b371 : ¬ v 371 := u3x0 h.g54.c7343 (neg2 b199) b27
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b60 : v 60 := u5x4 h.g38.c4919 b7 b36 (neg2 b168) b189
  have b25 : v 25 := u16x9 (d9287 v h) (neg2 b6) (neg2 b41) b189 b17 (neg2 b35) (neg2 b270) b371 b343 b315 (neg2 b43) b7 b27 (neg2 b262) (neg2 b168) (neg2 b1)
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b11 : v 11 := u12x0 (d10241 v h) (neg2 b212) b189 (neg2 b35) b336 b364 (neg2 b60) b4 (neg2 b8) b3 (neg2 b6) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d10708 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 240 ∨ ¬ v 6 ∨ v 4 ∨ v 17 ∨ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 271 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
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
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b365 : ¬ v 365 := u2x0 (d8083 v h) b17
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b281 : ¬ v 281 := u2x0 (d8062 v h) b17
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b19 : ¬ v 19 := u4x3 (d8710 v h) b17 b35 b5
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g36.c4668 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b18 : v 18 := u8x0 (d10705 v h) b311 b367 b339 (neg2 b225) b17 b5 (neg2 b158)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  have b163 : ¬ v 163 := u10x7 (d10671 v h) b19 b20 b35 b365 b337 b309 b281 (neg2 b240) (neg2 b199)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b49 : v 49 := u5x3 h.g33.c4209 b17 b127 b163 b235
  have b38 : ¬ v 38 := u4x3 h.g4.c403 (neg2 b18) (neg2 b22) (neg2 b34)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b21 : v 21 := u5x0 h.g40.c5293 (neg2 b136) b163 b53 b235
  have b11 : ¬ v 11 := u4x1 h.g0.c51 (neg2 b9) (neg2 b21) (neg2 b22)
  have b12 : v 12 := u8x1 (d10151 v h) b4 b336 b364 (neg2 b212) b11 b3 b2
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  exact u4x4 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b59) (neg2 b62)

theorem d10709 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b240 : v 240 := u10x0 (d10707 v h) (neg2 b8) (neg2 b6) b4 (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b35 : v 35 := u11x0 (d10708 v h) (neg2 b240) (neg2 b6) b4 b17 b5 (neg2 b34) b3 b7 b271 (neg2 b1)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  exact u5x5 (d10555 v h) (neg2 b270) (neg2 b34) (neg2 b35) (neg2 b163) (neg2 b158)

theorem d10710 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b8 : ¬ v 8 := u9x0 (d10709 v h) (neg2 b6) b4 (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b35 : v 35 := u11x0 (d10708 v h) (neg2 b240) (neg2 b6) b4 b17 b5 (neg2 b34) b3 b7 b271 (neg2 b1)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b33 : ¬ v 33 := u4x0 h.g7.c619 (neg2 b36) (neg2 b41) (neg2 b44)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b112 : ¬ v 112 := u3x0 h.g22.c3185 (neg2 b68) b7
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b95 : v 95 := u2x1 h.g31.c4004 (neg2 b238)
  have b58 : v 58 := u3x2 h.g25.c3481 (neg2 b156) (neg2 b95)
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  exact u4x4 h.g8.c681 (neg2 b34) (neg2 b36) (neg2 b58) (neg2 b60)

theorem d10711 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b6 : ¬ v 6 := u8x0 (d10710 v h) b4 (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b49 : v 49 := u5x3 h.g33.c4209 b17 b127 b163 b235
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b51 : ¬ v 51 := u4x3 h.g8.c702 (neg2 b41) (neg2 b43) (neg2 b49)
  have b198 : v 198 := u6x2 (d8516 v h) (neg2 b70) b6 b51 (neg2 b199) b5
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  exact u4x4 h.g1.c117 (neg2 b1) (neg2 b11) (neg2 b41) (neg2 b46)

theorem d10712 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 59 ∨ ¬ v 6 ∨ ¬ v 4 ∨ v 17 ∨ v 265 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ v 271 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b60 : ¬ v 60 := u4x3 h.g4.c350 (neg2 b6) (neg2 b8) (neg2 b59)
  have b20 : ¬ v 20 := u4x3 h.g2.c205 (neg2 b4) (neg2 b8) (neg2 b18)
  have b189 : v 189 := u5x3 h.g38.c4910 b7 b36 b153 b60
  have b267 : v 267 := u5x0 (d10668 v h) b20 b265 b269 b271
  exact u3x3 h.g45.c6480 (neg2 b267) (neg2 b189) b17

theorem d10713 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 4 ∨ v 17 ∨ v 5 ∨ ¬ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : ¬ v 17 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b236 : ¬ v 236 := u2x0 (d7962 v h) b7
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u4x3 (d8710 v h) b17 b35 b5
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b367 : ¬ v 367 := u3x0 h.g54.c7310 (neg2 b199) b19
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b18 : v 18 := u8x0 (d10705 v h) b311 b367 b339 (neg2 b225) b17 b5 (neg2 b158)
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b26 : v 26 := u5x0 h.g36.c4539 b132 (neg2 b158) b204 b58
  have b237 : ¬ v 237 := u2x0 h.g31.c3996 b94
  have b8 : ¬ v 8 := u11x0 (d10712 v h) (neg2 b18) (neg2 b59) (neg2 b6) (neg2 b4) b17 b265 (neg2 b34) b153 b7 b271
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b25 : v 25 := u5x0 h.g34.c4285 b132 b168 b204 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b68 : v 68 := u7x0 (d8403 v h) b33 b66 (neg2 b34) (neg2 b18) b17 b67
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b239 : ¬ v 239 := u3x0 h.g32.c4013 (neg2 b68) b7
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b238 : v 238 := u5x3 h.g32.c4020 (neg2 b240) b236 b237 b239
  have b95 : ¬ v 95 := u3x1 h.g25.c3481 (neg2 b156) b58
  exact u2x2 h.g31.c4004 (neg2 b238) b95

theorem d10714 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 189 ∨ v 307 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 262 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : v 225 := u5x4 h.g38.c4908 b7 b36 b153 b189
  have b240 : ¬ v 240 := u5x4 h.g38.c4909 b7 b36 b153 b189
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d10715 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : ¬ v 5 := u7x0 (d10679 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : ¬ v 17 := u7x0 (d10704 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b4 : v 4 := u7x0 (d10711 v h) (neg2 b41) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : ¬ v 6 := u10x0 (d10713 v h) (neg2 b4) b17 b5 (neg2 b41) (neg2 b34) b153 b7 b204 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b36 : v 36 := u7x0 (d10714 v h) b189 b307 b3 b7 b204 (neg2 b262)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b198 : ¬ v 198 := u8x0 (d10703 v h) (neg2 b12) b6 b67 (neg2 b9) b5 b3 b2
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  exact u5x5 h.g39.c5023 b20 b127 b163 b52 (neg2 b240)

theorem d10716 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ v 4 ∨ ¬ v 5 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b25 : v 25 := u5x0 h.g34.c4302 b132 b41 b204 b240
  have b43 : v 43 := u6x1 (d10597 v h) b240 (neg2 b5) b132 b204 (neg2 b1)
  have b11 : ¬ v 11 := u8x0 (d9907 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b9 : ¬ v 9 := u8x0 (d9906 v h) (neg2 b25) (neg2 b43) b204 b240 b132 (neg2 b5) (neg2 b1)
  have b273 : v 273 := u6x2 (d10281 v h) b4 b11 b41 b3 b2
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  exact u2x2 h.g46.c6529 (neg2 b273) b136

theorem d10717 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 4 ∨ v 41 ∨ v 3 ∨ v 122 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d10718 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 4 ∨ v 41 ∨ v 3 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  exact u5x5 (d9995 v h) b4 (neg2 b194) b305 b308 b2

theorem d10719 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 6 ∨ v 225 ∨ ¬ v 36 ∨ v 189 ∨ ¬ v 5 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d10720 (v : Nat → Prop) (h : Inputs v) : v 308 ∨ v 10 ∨ ¬ v 36 ∨ v 276 ∨ ¬ v 240 ∨ v 4 ∨ ¬ v 5 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : ¬ v 308 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  have b275 : ¬ v 275 := u2x0 h.g46.c6545 b208
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b61 : ¬ v 61 := u4x3 h.g2.c172 (neg2 b1) (neg2 b9) (neg2 b57)
  have b45 : v 45 := u5x2 h.g40.c5226 b10 (neg2 b136) b194 b61
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b44 : v 44 := u8x5 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b43 b292
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  exact u4x4 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d10721 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 276 ∨ ¬ v 240 ∨ v 4 ∨ ¬ v 5 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b10 : ¬ v 10 := u8x0 (d10719 v h) (neg2 b8) (neg2 b6) b225 (neg2 b36) b189 (neg2 b5) b153
  have b308 : v 308 := u11x0 (d10720 v h) b10 (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) b41 (neg2 b34) b3 (neg2 b1)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b335 : ¬ v 335 := u3x0 h.g51.c7044 (neg2 b194) b4
  have b363 : ¬ v 363 := u3x0 h.g54.c7276 (neg2 b194) b4
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b46 : v 46 := u5x2 h.g41.c5528 b12 b122 b54 b230
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  have b45 : ¬ v 45 := u4x2 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b46)
  exact u5x5 h.g40.c5230 b10 (neg2 b136) b45 b53 b230

theorem d10722 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 276 ∨ ¬ v 240 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 269 ∨ v 271 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b8 : ¬ v 8 := u11x0 (d10721 v h) (neg2 b6) (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) b41 (neg2 b34) b3 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b10 : v 10 := u11x1 (d10720 v h) b308 (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) b41 (neg2 b34) b3 (neg2 b1)
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  exact u6x6 (d10281 v h) b4 b11 b273 b41 b3 b2

theorem d10723 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b240 : v 240 := u8x0 (d10716 v h) b4 (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b6 : ¬ v 6 := u13x0 (d10722 v h) (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) (neg2 b17) b41 (neg2 b34) b3 b269 b271 (neg2 b1)
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b8 : v 8 := u3x2 h.g48.c6822 (neg2 b308) (neg2 b240)
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b38 : v 38 := u5x1 h.g42.c5664 b22 b46 b54 (neg2 b248)
  have b12 : v 12 := u5x0 h.g41.c5529 b122 b46 b54 (neg2 b248)
  exact u4x4 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36) (neg2 b38)

theorem d10724 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 317 ∨ v 345 ∨ v 373 ∨ v 36 ∨ v 33 ∨ ¬ v 43 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b318 : ¬ v 318 := u3x0 h.g49.c6904 (neg2 b199) b35
  have b346 : ¬ v 346 := u3x0 h.g52.c7136 (neg2 b199) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b225 : ¬ v 225 := u8x4 (d8378 v h) b33 b374 b346 b318 b373 b345 b317
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  exact u9x9 (d10215 v h) b42 b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)

theorem d10725 (v : Nat → Prop) (h : Inputs v) : v 240 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b240 : ¬ v 240 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u8x0 (d10723 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b18 : ¬ v 18 := u7x5 (d10060 v h) b204 (neg2 b17) b41 b240 b132 (neg2 b158)
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b25 : v 25 := u5x0 h.g34.c4302 b132 b41 b204 b240
  have b43 : v 43 := u6x1 (d10597 v h) b240 (neg2 b5) b132 b204 (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b8 : v 8 := u3x2 h.g45.c6441 (neg2 b262) (neg2 b168)
  have b33 : ¬ v 33 := u4x2 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b373 : ¬ v 373 := u3x0 h.g55.c7361 (neg2 b168) b36
  have b345 : ¬ v 345 := u3x0 h.g52.c7129 (neg2 b168) b36
  have b317 : ¬ v 317 := u3x0 h.g49.c6897 (neg2 b168) b36
  have b6 : ¬ v 6 := u13x0 (d10724 v h) b317 b345 b373 b36 b33 (neg2 b43) (neg2 b4) b41 (neg2 b34) b3 b7 (neg2 b1)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b189 : v 189 := u7x1 (d10714 v h) b36 b307 b3 b7 b204 (neg2 b262)
  have b225 : ¬ v 225 := u3x1 h.g48.c6819 (neg2 b308) b3
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b50 : ¬ v 50 := u4x2 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b52)
  have b384 : ¬ v 384 := u3x0 h.g56.c7451 (neg2 b199) b59
  have b356 : ¬ v 356 := u3x0 h.g53.c7219 (neg2 b199) b59
  have b300 : ¬ v 300 := u3x0 h.g48.c6755 (neg2 b199) b59
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b94 : ¬ v 94 := u3x1 h.g22.c3109 (neg2 b102) b58
  have b127 : v 127 := u5x1 h.g35.c4462 b18 (neg2 b158) b50 b235
  exact u9x9 (d9189 v h) (neg2 b127) b94 b300 b356 b384 b299 b383 b355 b59

theorem d10726 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 240 ∨ ¬ v 4 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b189 : v 189 := u5x3 h.g38.c4909 b7 b36 b153 (neg2 b240)
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b321 : ¬ v 321 := u3x0 h.g50.c6927 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b44 : v 44 := u10x8 (d8951 v h) (neg2 b240) b293 b321 b349 b377 b320 b348 b376 b292
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42) (neg2 b44)

theorem d10727 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 6 ∨ v 168 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b59 : ¬ v 59 := u6x0 (d10631 v h) (neg2 b189) (neg2 b4) (neg2 b6) (neg2 b5) (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  exact u4x4 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26) (neg2 b27)

theorem d10728 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 6 ∨ ¬ v 4 ∨ v 41 ∨ v 3 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b42 : ¬ v 42 := u4x2 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b43)
  have b321 : ¬ v 321 := u3x0 h.g50.c6928 (neg2 b194) b42
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  exact u5x5 (d10287 v h) (neg2 b225) b86 b42 b41 b3

theorem d10729 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 225 ∨ ¬ v 36 ∨ v 189 ∨ ¬ v 267 ∨ v 8 ∨ ¬ v 240 ∨ ¬ v 4 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b11 : ¬ v 11 := u4x1 h.g0.c33 (neg2 b1) (neg2 b17) (neg2 b22)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b18 : ¬ v 18 := u4x0 h.g4.c403 (neg2 b22) (neg2 b34) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g3.c263 (neg2 b4) (neg2 b34) (neg2 b38)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b46 : ¬ v 46 := u4x3 h.g7.c636 (neg2 b36) (neg2 b38) (neg2 b44)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  exact u5x5 h.g41.c5524 b12 b122 b46 b194 b62

theorem d10730 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b4 : v 4 := u8x0 (d10723 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b240 : v 240 := u8x0 (d10725 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b8 : ¬ v 8 := u8x0 (d10726 v h) (neg2 b240) (neg2 b4) b41 (neg2 b34) b3 b7 b2
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b189 : ¬ v 189 := u10x0 (d10727 v h) (neg2 b6) b168 (neg2 b4) (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  have b22 : ¬ v 22 := u13x0 (d10729 v h) b225 (neg2 b36) b189 (neg2 b267) b8 (neg2 b240) (neg2 b4) (neg2 b17) b41 (neg2 b34) b3 (neg2 b1)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d10731 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 6 ∨ v 168 ∨ ¬ v 5 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b377 : ¬ v 377 := u3x0 h.g55.c7391 (neg2 b189) b41
  have b349 : ¬ v 349 := u3x0 h.g52.c7159 (neg2 b189) b41
  have b293 : ¬ v 293 := u3x0 h.g47.c6695 (neg2 b189) b41
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b42 : v 42 := u9x0 (d10215 v h) b349 b377 b293 (neg2 b230) b348 b376 b292 (neg2 b102)
  have b43 : v 43 := u5x2 h.g37.c4714 b6 b122 (neg2 b199) b59
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  exact u4x4 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b42) (neg2 b43)

theorem d10732 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 189 ∨ v 38 ∨ ¬ v 176 ∨ ¬ v 272 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 17 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b176 : v 176 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b272 : v 272 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b25 : v 25 := u4x1 (d8039 v h) b204 (neg2 b225) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b49 : v 49 := u5x3 h.g33.c4147 b3 b122 b41 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b54 : v 54 := u5x3 h.g42.c5654 b22 b38 (neg2 b176) b235
  have b58 : v 58 := u5x4 h.g36.c4539 b26 b132 (neg2 b158) b204
  have b11 : ¬ v 11 := u4x1 h.g1.c145 (neg2 b1) (neg2 b49) (neg2 b54)
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  exact u5x5 h.g41.c5479 b11 b38 b153 b189 b62

theorem d10733 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 36 ∨ v 6 ∨ ¬ v 240 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 292 ∨ v 85 ∨ ¬ v 34 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b44 : v 44 := u8x5 (d8994 v h) (neg2 b199) b376 b320 b348 (neg2 b240) b43 b292
  have b42 : v 42 := u8x2 (d9093 v h) (neg2 b230) b43 b376 b348 b320 b85 (neg2 b199)
  exact u4x4 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b42) (neg2 b44)

theorem d10734 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 11 ∨ v 22 ∨ v 38 ∨ v 163 ∨ v 168 ∨ ¬ v 5 ∨ v 41 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b235 : v 235 := u5x4 h.g42.c5645 b22 b38 b163 b54
  have b62 : v 62 := u5x4 h.g42.c5647 b22 b38 b163 b54
  have b27 : v 27 := u5x0 h.g37.c4779 b132 b168 b51 (neg2 b235)
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b25 : ¬ v 25 := u4x2 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b27)
  exact u4x4 (d8040 v h) b204 b25 b41 b57

theorem d10735 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : v 4 := u8x0 (d10723 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b240 : v 240 := u8x0 (d10725 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b8 : ¬ v 8 := u8x0 (d10726 v h) (neg2 b240) (neg2 b4) b41 (neg2 b34) b3 b7 b2
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b6 : ¬ v 6 := u8x0 (d10730 v h) (neg2 b5) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b189 : ¬ v 189 := u9x0 (d10731 v h) b6 b168 (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b225 : ¬ v 225 := u13x0 (d10732 v h) b189 b38 (neg2 b176) (neg2 b272) (neg2 b4) (neg2 b5) (neg2 b17) b41 b3 b132 b204 (neg2 b1)
  have b22 : ¬ v 22 := u13x0 (d10729 v h) b225 (neg2 b36) b189 (neg2 b267) b8 (neg2 b240) (neg2 b4) (neg2 b17) b41 (neg2 b34) b3 (neg2 b1)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b49 : ¬ v 49 := u11x0 (d10734 v h) (neg2 b11) b22 b38 b163 b168 (neg2 b5) b41 b132 b204 (neg2 b1)
  have b230 : v 230 := u5x4 h.g33.c4146 b3 b122 b41 b49
  have b57 : v 57 := u5x4 h.g33.c4148 b3 b122 b41 b49
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b62 : ¬ v 62 := u4x3 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  exact u5x5 h.g42.c5668 b30 b132 b168 b204 b62

theorem d10736 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 36 ∨ ¬ v 35 ∨ v 4 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b44 : v 44 := u5x2 h.g38.c4954 b8 b122 b194 (neg2 b240)
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b43 : ¬ v 43 := u4x2 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b44)
  exact u8x8 (d9093 v h) (neg2 b230) b43 b42 b376 b348 b320 b85 (neg2 b199)

theorem d10737 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u7x0 (d10735 v h) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : v 8 := u10x0 (d10736 v h) (neg2 b36) (neg2 b35) b4 b41 (neg2 b34) b3 b132 b204 (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b22 : ¬ v 22 := u4x3 h.g0.c33 (neg2 b1) (neg2 b11) (neg2 b17)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  exact u5x5 h.g42.c5591 b22 b127 b163 b54 b235

theorem d10738 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 4 ∨ v 5 ∨ v 41 ∨ ¬ v 34 ∨ v 153 ∨ v 3 ∨ ¬ v 199 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  exact u5x5 h.g36.c4667 b5 b35 b153 (neg2 b199) b225

theorem d10739 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 307 ∨ ¬ v 4 ∨ v 127 ∨ ¬ v 17 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b240 : ¬ v 240 := u8x1 (d10726 v h) (neg2 b8) (neg2 b4) b41 (neg2 b34) b3 b7 b2
  have b189 : v 189 := u7x1 (d10714 v h) b36 b307 b3 b7 b204 (neg2 b262)
  have b168 : v 168 := u4x1 h.g38.c4853 b132 b204 b240
  have b18 : ¬ v 18 := u7x5 (d10060 v h) b204 (neg2 b17) b41 b240 b132 (neg2 b158)
  have b225 : ¬ v 225 := u5x4 h.g33.c4144 b3 b122 b41 (neg2 b189)
  have b230 : v 230 := u5x4 h.g33.c4143 b3 b122 b41 (neg2 b189)
  have b50 : v 50 := u5x3 h.g35.c4463 b18 b127 (neg2 b158) (neg2 b230)
  have b52 : v 52 := u5x3 h.g38.c4923 b7 b36 (neg2 b168) b225
  exact u4x4 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50) (neg2 b52)

theorem d10740 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b5 : ¬ v 5 := u7x0 (d10735 v h) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b4 : v 4 := u7x0 (d10737 v h) (neg2 b17) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : ¬ v 6 := u8x0 (d10738 v h) (neg2 b4) b5 b41 (neg2 b34) b153 b3 (neg2 b199)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b8 : ¬ v 8 := u11x0 (d10739 v h) b307 (neg2 b4) b127 (neg2 b17) b41 (neg2 b34) b3 b7 b204 b2
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b198 : ¬ v 198 := u8x0 (d10703 v h) (neg2 b12) b6 b67 (neg2 b9) b5 b3 b2
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b51)
  have b230 : v 230 := u5x4 h.g33.c4146 b3 b122 b41 b49
  exact u4x4 (d9959 v h) b50 (neg2 b230) b49 (neg2 b158)

theorem d10741 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 276 ∨ v 4 ∨ ¬ v 5 ∨ v 41 ∨ ¬ v 34 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b240 : v 240 := u8x0 (d10716 v h) b4 (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b8 : ¬ v 8 := u11x0 (d10721 v h) (neg2 b6) (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) b41 (neg2 b34) b3 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b10 : v 10 := u11x1 (d10720 v h) b308 (neg2 b36) b276 (neg2 b240) b4 (neg2 b5) b41 (neg2 b34) b3 (neg2 b1)
  have b57 : v 57 := u5x4 h.g33.c4142 b3 b122 b41 b194
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b59 : ¬ v 59 := u4x3 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b57)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b27 : v 27 := u5x0 h.g37.c4777 b132 b168 (neg2 b199) b59
  have b273 : ¬ v 273 := u2x0 h.g46.c6529 b136
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b11 : v 11 := u6x1 (d10281 v h) b4 b273 b41 b3 b2
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  exact u4x4 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b57) (neg2 b62)

theorem d10742 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3103 (neg2 b102) b2
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b240 : v 240 := u8x0 (d10716 v h) b4 (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b6 : ¬ v 6 := u11x0 (d10741 v h) (neg2 b36) b276 b4 (neg2 b5) b41 (neg2 b34) b3 b132 b204 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b43 : v 43 := u11x0 (d10733 v h) (neg2 b36) b6 (neg2 b240) b376 b348 b320 b292 b85 (neg2 b34) (neg2 b1)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b49 : v 49 := u4x0 (d7999 v h) b235 b17 b163
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b8 : v 8 := u3x2 h.g48.c6822 (neg2 b308) (neg2 b240)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b51 : ¬ v 51 := u4x3 h.g1.c142 (neg2 b1) (neg2 b5) (neg2 b49)
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b91 : ¬ v 91 := u3x1 h.g22.c3149 (neg2 b107) b51
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b192 : ¬ v 192 := u2x0 h.g28.c3706 b91
  have b12 : v 12 := u5x0 h.g41.c5528 b122 b46 b54 b230
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b193 : v 193 := u5x4 h.g28.c3722 (neg2 b194) b190 b191 b192
  have b38 : ¬ v 38 := u4x3 h.g3.c272 (neg2 b8) (neg2 b12) (neg2 b36)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b68 : ¬ v 68 := u3x1 h.g28.c3715 (neg2 b193) b2
  have b22 : v 22 := u5x0 h.g42.c5645 b38 b163 b54 b235
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b21 : v 21 := u5x1 h.g12.c1331 b17 b66 (neg2 b75) b68
  exact u4x4 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21) (neg2 b22)

theorem d10743 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 225 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : ¬ v 225 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : v 4 := u7x0 (d10742 v h) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b292 : ¬ v 292 := u2x0 (d8064 v h) b41
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b240 : ¬ v 240 := u8x1 (d10726 v h) (neg2 b8) (neg2 b4) b41 (neg2 b34) b3 b7 b2
  have b189 : v 189 := u5x3 h.g38.c4908 b7 b36 b153 b225
  have b26 : v 26 := u5x0 h.g35.c4537 b132 (neg2 b158) b204 b240
  have b43 : v 43 := u6x1 (d10597 v h) b240 (neg2 b5) b132 b204 (neg2 b1)
  have b306 : ¬ v 306 := u6x0 (d9301 v h) b204 (neg2 b26) b240 b132 (neg2 b262)
  have b235 : v 235 := u4x1 (d8014 v h) b17 b41 (neg2 b189)
  exact u9x9 (d10388 v h) (neg2 b189) (neg2 b4) b41 b306 (neg2 b43) b292 b3 (neg2 b235) b2

theorem d10744 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b4 : v 4 := u7x0 (d10742 v h) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  have b8 : ¬ v 8 := u8x0 (d10743 v h) b225 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b270 : ¬ v 270 := u2x0 h.g45.c6504 b168
  have b272 : v 272 := u4x3 h.g46.c6528 b269 b270 b271
  have b267 : v 267 := u2x1 (d7544 v h) (neg2 b272)
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b189 : ¬ v 189 := u10x0 (d10727 v h) (neg2 b6) b168 (neg2 b4) (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b36 : v 36 := u5x1 h.g38.c4909 b7 b153 b189 (neg2 b240)
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b337 : ¬ v 337 := u2x0 (d8076 v h) b17
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b43 : v 43 := u18x11 (d10646 v h) (neg2 b6) b20 (neg2 b18) (neg2 b4) b308 b237 b168 (neg2 b267) b337 b309 b73 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b53 : ¬ v 53 := u4x3 h.g1.c144 (neg2 b1) (neg2 b9) (neg2 b49)
  exact u5x5 h.g40.c5203 b10 b122 b45 b53 b230

theorem d10745 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : v 4 := u7x0 (d10742 v h) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b225 : ¬ v 225 := u6x0 (d10728 v h) (neg2 b6) (neg2 b4) b41 b3 (neg2 b199)
  have b8 : ¬ v 8 := u8x0 (d10743 v h) b225 (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b230 : v 230 := u8x0 (d10744 v h) (neg2 b6) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b27 : ¬ v 27 := u4x3 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b26)
  have b59 : v 59 := u5x4 h.g37.c4777 b27 b132 b168 (neg2 b199)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g4.c344 (neg2 b4) (neg2 b6) (neg2 b59)
  have b194 : v 194 := u4x3 (d7986 v h) b3 b41 b57
  exact u4x4 (d9143 v h) b58 (neg2 b194) b57 (neg2 b158)

theorem d10746 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 38 ∨ ¬ v 12 ∨ v 168 ∨ v 189 ∨ ¬ v 267 ∨ v 163 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b25 : v 25 := u4x1 (d8039 v h) b204 (neg2 b225) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b49 : v 49 := u5x3 h.g33.c4147 b3 b122 b41 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g0.c58 (neg2 b1) (neg2 b5) (neg2 b25)
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b59 : v 59 := u5x4 h.g37.c4777 b27 b132 b168 (neg2 b199)
  have b22 : ¬ v 22 := u4x3 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18)
  have b57 : ¬ v 57 := u4x2 h.g2.c170 (neg2 b1) (neg2 b5) (neg2 b59)
  have b11 : ¬ v 11 := u11x1 (d10734 v h) (neg2 b49) b22 b38 b163 b168 (neg2 b5) b41 b132 b204 (neg2 b1)
  have b58 : v 58 := u4x0 (d9143 v h) (neg2 b194) b57 (neg2 b158)
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  exact u4x4 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58) (neg2 b62)

theorem d10747 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ ¬ v 11 ∨ v 38 ∨ ¬ v 12 ∨ v 168 ∨ ¬ v 267 ∨ v 163 ∨ ¬ v 4 ∨ ¬ v 5 ∨ v 41 ∨ v 3 ∨ v 132 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b132 : ¬ v 132 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b49 : v 49 := u4x2 (d7990 v h) b230 b3 b41
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b22 : v 22 := u11x2 (d10734 v h) (neg2 b49) (neg2 b11) b38 b163 b168 (neg2 b5) b41 b132 b204 (neg2 b1)
  exact u4x4 h.g2.c207 (neg2 b4) (neg2 b12) (neg2 b18) (neg2 b22)

theorem d10748 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b4 : v 4 := u7x0 (d10742 v h) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : ¬ v 6 := u7x0 (d10745 v h) (neg2 b5) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b36 : v 36 := u7x0 (d10714 v h) b189 b307 b3 b7 b204 (neg2 b262)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b38 : ¬ v 38 := u4x3 h.g3.c263 (neg2 b4) (neg2 b12) (neg2 b34)
  have b225 : ¬ v 225 := u14x0 (d10746 v h) b38 (neg2 b12) b168 b189 (neg2 b267) b163 (neg2 b4) (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b11 : v 11 := u5x0 h.g41.c5486 b38 (neg2 b176) b189 b225
  have b230 : v 230 := u14x0 (d10747 v h) (neg2 b11) b38 (neg2 b12) b168 (neg2 b267) b163 (neg2 b4) (neg2 b5) b41 b3 b132 b204 (neg2 b1)
  have b26 : v 26 := u5x0 h.g36.c4538 b132 (neg2 b158) b204 (neg2 b230)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b62 : v 62 := u5x4 h.g42.c5668 b30 b132 b168 b204
  have b57 : ¬ v 57 := u4x2 h.g2.c173 (neg2 b1) (neg2 b11) (neg2 b62)
  have b59 : ¬ v 59 := u4x2 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b62)
  have b58 : ¬ v 58 := u4x2 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b62)
  exact u5x5 (d9170 v h) b59 b58 (neg2 b199) b57 (neg2 b158)

theorem d10749 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d10748 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b362 : ¬ v 362 := u3x0 h.g54.c7268 (neg2 b158) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b189 : ¬ v 189 := u5x0 (d10717 v h) b4 b41 b3 b122
  have b225 : ¬ v 225 := u5x0 (d10718 v h) b4 b41 b3 b2
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b8 : v 8 := u10x0 (d10736 v h) (neg2 b36) (neg2 b35) b4 b41 (neg2 b34) b3 b132 b204 (neg2 b1)
  have b6 : ¬ v 6 := u4x0 h.g3.c266 (neg2 b8) (neg2 b35) (neg2 b36)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b363 : ¬ v 363 := u3x0 h.g54.c7277 (neg2 b199) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b335 : ¬ v 335 := u3x0 h.g51.c7045 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b235 : ¬ v 235 := u5x4 (d9801 v h) b6 b306 b3 (neg2 b199)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b49 : v 49 := u4x3 (d8017 v h) b17 b235 b41
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b11 : v 11 := u12x0 (d10617 v h) b363 b335 (neg2 b248) b362 b334 (neg2 b36) b189 b225 (neg2 b8) b3 b2
  have b194 : v 194 := u4x3 (d7984 v h) b230 b3 b41
  have b43 : v 43 := u5x2 h.g37.c4712 b6 b122 (neg2 b199) b230
  have b54 : ¬ v 54 := u4x3 h.g1.c145 (neg2 b1) (neg2 b11) (neg2 b49)
  have b18 : v 18 := u3x2 h.g45.c6481 (neg2 b267) (neg2 b194)
  have b44 : ¬ v 44 := u4x3 h.g7.c630 (neg2 b35) (neg2 b36) (neg2 b43)
  have b19 : ¬ v 19 := u4x0 (d10305 v h) (neg2 b34) b5 (neg2 b18)
  have b20 : ¬ v 20 := u4x1 h.g4.c401 (neg2 b18) (neg2 b34) (neg2 b36)
  have b52 : v 52 := u5x3 h.g39.c5040 b20 b127 b44 b235
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b50 : ¬ v 50 := u4x2 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b52)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b92 : ¬ v 92 := u5x4 h.g19.c2512 b50 b69 b54 b71
  exact u2x2 h.g29.c3747 (neg2 b198) b92

theorem d10750 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 3 ∨ v 7 ∨ v 204 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : ¬ v 204 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : ¬ v 2 := u2x0 (d9839 v h) (neg2 b1)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b41 : ¬ v 41 := u6x0 (d10715 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b17 : ¬ v 17 := u6x0 (d10740 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b5 : ¬ v 5 := u6x0 (d10748 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b4 : v 4 := u6x0 (d10749 v h) (neg2 b34) b3 b7 b204 (neg2 b1)
  have b6 : ¬ v 6 := u8x0 (d10738 v h) (neg2 b4) b5 b41 (neg2 b34) b153 b3 (neg2 b199)
  have b163 : ¬ v 163 := u3x1 h.g45.c6440 (neg2 b262) b6
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x1 h.g22.c3144 (neg2 b107) b5
  have b189 : ¬ v 189 := u3x1 h.g45.c6480 (neg2 b267) b17
  have b36 : v 36 := u7x0 (d10714 v h) b189 b307 b3 b7 b204 (neg2 b262)
  have b8 : ¬ v 8 := u4x1 h.g3.c261 (neg2 b4) (neg2 b34) (neg2 b36)
  have b168 : ¬ v 168 := u3x1 h.g45.c6441 (neg2 b262) b8
  have b240 : v 240 := u4x3 h.g38.c4853 b132 b168 b204
  have b276 : ¬ v 276 := u3x0 h.g46.c6557 (neg2 b240) b7
  have b308 : ¬ v 308 := u3x0 h.g48.c6822 (neg2 b240) b8
  have b273 : v 273 := u4x0 (d8060 v h) b275 b276 b274
  have b306 : v 306 := u4x1 (d9411 v h) b3 b307 b308
  have b136 : v 136 := u2x1 h.g46.c6529 (neg2 b273)
  have b176 : v 176 := u2x1 h.g48.c6802 (neg2 b306)
  have b9 : v 9 := u2x1 (d8050 v h) (neg2 b136)
  have b12 : v 12 := u3x2 h.g45.c6443 (neg2 b262) (neg2 b176)
  have b198 : ¬ v 198 := u8x0 (d10703 v h) (neg2 b12) b6 b67 (neg2 b9) b5 b3 b2
  have b51 : v 51 := u6x3 (d8516 v h) (neg2 b70) b6 b198 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b19 : v 19 := u3x2 h.g28.c3742 (neg2 b197) (neg2 b75)
  have b35 : v 35 := u3x0 (d8738 v h) b5 (neg2 b19)
  have b20 : ¬ v 20 := u4x2 (d9352 v h) (neg2 b19) (neg2 b36) b5
  have b52 : ¬ v 52 := u4x3 h.g7.c658 (neg2 b35) (neg2 b36) (neg2 b51)
  exact u5x5 h.g39.c5023 b20 b127 b163 b52 (neg2 b240)

theorem d10758 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 101 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b118 : v 118 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b81 : v 81 := u2x1 h.g23.c3226 (neg2 b118)
  have b4 : v 4 := u3x2 h.g23.c3228 (neg2 b118) (neg2 b69)
  have b33 : v 33 := u2x1 (d7928 v h) (neg2 b81)
  have b34 : v 34 := u3x2 h.g22.c3098 (neg2 b101) (neg2 b81)
  exact u4x4 h.g3.c253 (neg2 b3) (neg2 b4) (neg2 b33) (neg2 b34)

theorem d10763 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 43 ∨ ¬ v 41 ∨ v 73 ∨ ¬ v 69 ∨ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b12 : v 12 := u5x2 h.g11.c1156 b6 (neg2 b69) b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  exact u4x4 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41) (neg2 b46)

theorem d10768 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 206 ∨ v 170 ∨ v 242 ∨ v 241 ∨ v 205 ∨ v 169 ∨ v 136 ∨ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inl z))
  have b170 : ¬ v 170 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b243 : ¬ v 243 := u3x0 h.g32.c4042 (neg2 b84) b37
  have b171 : ¬ v 171 := u3x0 h.g27.c3578 (neg2 b84) b37
  have b207 : ¬ v 207 := u3x0 h.g29.c3810 (neg2 b84) b37
  have b244 : ¬ v 244 := u4x0 h.g32.c4045 b241 b242 b243
  have b172 : ¬ v 172 := u4x0 h.g27.c3581 b169 b170 b171
  have b208 : ¬ v 208 := u4x0 h.g29.c3813 b205 b206 b207
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d10770 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 265 ∨ v 21 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b262 : ¬ v 262 := u3x0 h.g45.c6442 (neg2 b172) b10
  have b266 : ¬ v 266 := u3x0 h.g45.c6475 (neg2 b172) b21
  have b267 : ¬ v 267 := u2x0 (d7541 v h) b262
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d10785 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 12 ∨ v 75 ∨ ¬ v 4 ∨ v 73 ∨ ¬ v 2 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : ¬ v 11 := u4x1 h.g0.c11 (neg2 b2) (neg2 b4) (neg2 b12)
  have b5 : v 5 := u4x3 (d7889 v h) b75 b76 b11
  have b43 : ¬ v 43 := u4x3 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c291 (neg2 b4) (neg2 b12) (neg2 b42)
  exact u5x5 h.g18.c2267 b43 b73 b46 b75 b76

theorem d10787 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 73 ∨ ¬ v 2 ∨ v 75 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 4 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x3 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  exact u5x5 h.g19.c2592 b51 b73 b54 b75 b76

theorem d10789 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 127 ∨ ¬ v 6 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b382 : v 382 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u2x1 (d8087 v h) (neg2 b382)
  have b59 : v 59 := u3x2 h.g55.c7435 (neg2 b382) (neg2 b127)
  exact u4x4 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57) (neg2 b59)

theorem d10790 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 6 ∨ ¬ v 69 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b217 : v 217 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b15 : v 15 := u2x1 (d7958 v h) (neg2 b217)
  have b16 : v 16 := u3x2 h.g30.c3866 (neg2 b217) (neg2 b69)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d10792 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 50 ∨ v 18 ∨ ¬ v 90 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b102 : ¬ v 102 := u2x1 h.g56.c7466 (neg2 b101)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b107 : ¬ v 107 := u2x0 (d7533 v h) b102
  have b105 : ¬ v 105 := u2x0 h.g22.c3127 b73
  have b106 : ¬ v 106 := u3x0 h.g22.c3141 (neg2 b90) b51
  exact u3x3 (d7935 v h) b106 b107 b105

theorem d10798 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 247 ∨ ¬ v 90 ∨ v 11 ∨ ¬ v 262 ∨ ¬ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : v 262 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b245 : ¬ v 245 := u2x0 (d7963 v h) b11
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b176 : ¬ v 176 := u3x1 h.g45.c6443 (neg2 b262) b12
  have b248 : ¬ v 248 := u4x0 h.g32.c4070 b245 b246 b247
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b325 : ¬ v 325 := u2x0 h.g50.c6959 b248
  exact u4x4 h.g50.c6967 (neg2 b90) b323 b324 b325

theorem d10805 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 15 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b148 : ¬ v 148 := u2x0 (d8053 v h) b15
  have b253 : ¬ v 253 := u2x0 (d7965 v h) b15
  have b217 : ¬ v 217 := u2x0 (d7958 v h) b15
  have b181 : ¬ v 181 := u2x0 (d7951 v h) b15
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b182 : ¬ v 182 := u3x0 h.g27.c3643 (neg2 b74) b24
  have b254 : ¬ v 254 := u3x0 h.g33.c4107 (neg2 b74) b24
  have b219 : ¬ v 219 := u3x0 h.g30.c3883 (neg2 b75) b24
  have b255 : ¬ v 255 := u3x0 h.g33.c4115 (neg2 b75) b24
  have b183 : ¬ v 183 := u3x0 h.g27.c3651 (neg2 b75) b24
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b220 : ¬ v 220 := u4x0 h.g30.c3888 b217 b218 b219
  have b256 : ¬ v 256 := u4x0 h.g33.c4120 b253 b254 b255
  exact u4x4 h.g44.c6072 b148 b184 b220 b256

theorem d10849 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 189 ∨ v 266 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr z))
  have b265 : ¬ v 265 := u2x0 (d8056 v h) b17
  have b267 : ¬ v 267 := u3x0 h.g45.c6480 (neg2 b189) b17
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d10877 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 2 ∨ v 72 ∨ v 71 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g8.c744 (neg2 b43) (neg2 b46) (neg2 b59)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d10878 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 2 ∨ v 72 ∨ v 71 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b54 : ¬ v 54 := u4x3 h.g8.c716 (neg2 b43) (neg2 b46) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d10888 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 373 ∨ v 35 ∨ v 196 ∨ v 254 ∨ ¬ v 84 ∨ v 197 ∨ v 255 ∨ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b255 : ¬ v 255 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  have b93 : ¬ v 93 := u3x1 h.g28.c3730 (neg2 b195) b59
  have b256 : v 256 := u2x1 h.g55.c7373 (neg2 b375)
  have b253 : ¬ v 253 := u2x0 h.g33.c4096 b93
  exact u4x4 h.g33.c4120 (neg2 b256) b253 b254 b255

theorem d10908 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 33 ∨ ¬ v 38 ∨ v 69 ∨ v 72 ∨ v 71 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d10911 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 158 ∨ v 49 ∨ v 90 ∨ v 50 ∨ v 155 ∨ v 154 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b91 : ¬ v 91 := u3x1 h.g23.c3215 (neg2 b115) b49
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b92 : v 92 := u4x3 h.g19.c2411 b89 b90 b91
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  exact u3x3 h.g26.c3488 (neg2 b157) (neg2 b92) b50

theorem d10912 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 49 ∨ v 90 ∨ v 50 ∨ v 155 ∨ v 114 ∨ v 154 ∨ v 34 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b114 : ¬ v 114 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b115 : ¬ v 115 := u8x0 (d10911 v h) (neg2 b158) b49 b90 b50 b155 b154 b34
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b92 : ¬ v 92 := u3x1 h.g23.c3223 (neg2 b116) b49
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u3x3 h.g25.c3480 (neg2 b156) (neg2 b91) b50

theorem d10913 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ v 72 ∨ v 71 ∨ ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b58 : ¬ v 58 := u4x3 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d10914 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 72 ∨ v 71 ∨ ¬ v 17 ∨ ¬ v 18 ∨ v 49 ∨ ¬ v 38 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u8x0 (d10908 v h) (neg2 b33) (neg2 b38) b69 b72 b71 (neg2 b18) (neg2 b17)
  have b57 : ¬ v 57 := u8x0 (d10913 v h) b69 b72 b71 (neg2 b17) (neg2 b18) (neg2 b38) (neg2 b33)
  have b25 : v 25 := u4x0 (d8046 v h) b57 b41 b49
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  exact u5x5 h.g14.c1617 b26 b69 b30 b71 b72

theorem d10921 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 60 ∨ v 20 ∨ v 62 ∨ ¬ v 57 ∨ v 77 ∨ v 22 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b23 : v 23 := u5x3 h.g13.c1460 b20 b77 b22 b80
  have b63 : v 63 := u5x3 h.g21.c3004 b60 b77 b62 b80
  exact u4x4 h.g5.c482 (neg2 b17) (neg2 b23) (neg2 b57) (neg2 b63)

theorem d10932 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 236 ∨ ¬ v 20 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b236 : v 236 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b8 : v 8 := u3x2 h.g31.c3990 (neg2 b236) (neg2 b69)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d10984 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ ¬ v 74 ∨ v 115 ∨ ¬ v 76 ∨ v 113 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : ¬ v 17 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b116 : ¬ v 116 := u3x0 h.g23.c3220 (neg2 b76) b17
  have b114 : ¬ v 114 := u3x0 h.g23.c3204 (neg2 b74) b17
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d10991 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 57 ∨ ¬ v 39 ∨ ¬ v 25 ∨ ¬ v 62 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u2x1 (d7925 v h) (neg2 b69)
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u5x5 h.g11.c1162 b6 (neg2 b69) b12 b14 b76

theorem d11009 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 57 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 39 ∨ ¬ v 25 ∨ ¬ v 62 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b12 : ¬ v 12 := u4x1 h.g4.c341 (neg2 b3) (neg2 b57) (neg2 b62)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  exact u5x5 h.g10.c1135 b6 b73 b12 b14 b76

theorem d11013 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ v 266 ∨ v 3 ∨ ¬ v 18 ∨ v 69 ∨ v 30 ∨ v 115 ∨ v 31 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b17 : v 17 := u2x1 (d8056 v h) (neg2 b265)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  exact u5x5 h.g14.c1623 b26 b69 b30 b31 b72

theorem d11015 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ ¬ v 18 ∨ v 115 ∨ v 3 ∨ v 69 ∨ ¬ v 57 ∨ ¬ v 27 ∨ v 30 ∨ v 31 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b266 : ¬ v 266 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b199 : v 199 := u9x0 (d11013 v h) b266 b3 (neg2 b18) b69 b30 b115 b31 (neg2 b25)
  have b5 : v 5 := u5x0 h.g36.c4669 b35 b153 (neg2 b199) b59
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b58 : ¬ v 58 := u4x3 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b57)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b189 : ¬ v 189 := u3x1 (d10849 v h) b17 b266
  exact u5x5 h.g35.c4431 b2 b34 (neg2 b158) b189 b58

theorem d11016 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 163 ∨ v 115 ∨ ¬ v 74 ∨ v 3 ∨ v 69 ∨ v 59 ∨ v 38 ∨ v 35 ∨ ¬ v 27 ∨ v 30 ∨ v 31 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b115 : ¬ v 115 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b373 : ¬ v 373 := u3x0 h.g55.c7360 (neg2 b163) b35
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b374 : ¬ v 374 := u3x0 h.g55.c7368 (neg2 b199) b35
  have b5 : v 5 := u5x0 h.g36.c4669 b35 b153 (neg2 b199) b59
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b375 : v 375 := u4x3 h.g55.c7381 (neg2 b84) b373 b374
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b248 : ¬ v 248 := u3x1 h.g55.c7379 (neg2 b375) b38
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b312 : ¬ v 312 := u2x0 h.g49.c6851 b248
  have b311 : ¬ v 311 := u3x0 h.g49.c6846 (neg2 b199) b19
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b309 : ¬ v 309 := u2x0 (d8069 v h) b17
  exact u5x5 h.g49.c6859 (neg2 b74) b309 b310 b311 b312

theorem d11017 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 30 ∨ v 76 ∨ v 73 ∨ ¬ v 39 ∨ ¬ v 25 ∨ ¬ v 62 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b27 : v 27 := u5x0 h.g15.c1704 b73 b30 b31 b76
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g8.c677 (neg2 b33) (neg2 b57) (neg2 b62)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b69 : ¬ v 69 := u8x0 (d10991 v h) (neg2 b27) b76 (neg2 b57) (neg2 b39) (neg2 b25) (neg2 b62) (neg2 b33)
  have b3 : ¬ v 3 := u9x0 (d11009 v h) (neg2 b57) (neg2 b27) b76 b73 (neg2 b39) (neg2 b25) (neg2 b62) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b74 : v 74 := u5x2 h.g21.c2905 b59 b73 b63 b76
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b266 : v 266 := u11x0 (d11015 v h) (neg2 b18) b115 b3 b69 (neg2 b57) (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b199 : ¬ v 199 := u13x0 (d11016 v h) (neg2 b163) b115 (neg2 b74) b3 b69 b59 b38 b35 (neg2 b27) b30 b31 (neg2 b25)
  have b1 : ¬ v 1 := u2x1 (d10596 v h) b199
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c372 (neg2 b18) (neg2 b26) (neg2 b27)
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b159 : v 159 := u5x1 h.g26.c3523 (neg2 b163) b160 b161 b162
  have b5 : v 5 := u2x1 (d7947 v h) (neg2 b159)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11019 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 5 ∨ v 189 ∨ v 113 ∨ v 3 ∨ v 57 ∨ ¬ v 27 ∨ v 30 ∨ v 31 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b225 : v 225 := u5x4 h.g44.c6127 b15 b40 b153 b189
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d11024 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 188 ∨ v 116 ∨ v 64 ∨ v 40 ∨ ¬ v 32 ∨ v 3 ∨ ¬ v 27 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b188 : ¬ v 188 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b56 : v 56 := u5x3 h.g44.c6135 b15 b40 b153 b64
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d11025 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 59 ∨ ¬ v 199 ∨ ¬ v 163 ∨ v 3 ∨ ¬ v 27 ∨ v 30 ∨ v 31 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b16 : ¬ v 16 := u4x1 h.g2.c242 (neg2 b6) (neg2 b27) (neg2 b32)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b184 : ¬ v 184 := u3x1 h.g45.c6445 (neg2 b262) b16
  have b362 : ¬ v 362 := u2x0 h.g54.c7266 b184
  have b5 : ¬ v 5 := u9x0 (d11024 v h) b188 b116 b64 b40 (neg2 b32) b3 (neg2 b27) (neg2 b25)
  have b225 : v 225 := u5x4 h.g36.c4667 b5 b35 b153 (neg2 b199)
  have b1 : v 1 := u5x1 (d8291 v h) (neg2 b199) (neg2 b163) b35 b5
  have b364 : ¬ v 364 := u3x0 h.g54.c7283 (neg2 b225) b3
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b363 : v 363 := u5x3 h.g54.c7290 (neg2 b72) b361 b362 b364
  have b220 : ¬ v 220 := u5x3 h.g44.c6132 b15 b40 b153 b64
  exact u2x2 h.g54.c7274 (neg2 b363) b220

theorem d11028 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 225 ∨ v 113 ∨ v 43 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 57 ∨ v 3 ∨ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b75 : v 75 := u5x3 h.g18.c2267 b43 b73 b46 b76
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b115 : ¬ v 115 := u3x0 h.g23.c3212 (neg2 b75) b17
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  exact u2x2 h.g30.c3913 (neg2 b224) b96

theorem d11029 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 59 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b194 : ¬ v 194 := u4x1 (d9143 v h) b58 b57 (neg2 b158)
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b41 : v 41 := u4x1 (d7986 v h) b3 b57 b194
  have b189 : ¬ v 189 := u5x3 (d7784 v h) b57 b383 b355 b327
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b2 : v 2 := u5x0 h.g35.c4431 b34 (neg2 b158) b189 b58
  have b1 : ¬ v 1 := u2x1 (d9839 v h) (neg2 b2)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b225 : v 225 := u5x4 h.g36.c4664 b5 b35 b153 b189
  have b39 : v 39 := u13x0 (d11028 v h) (neg2 b225) b113 b43 (neg2 b41) (neg2 b26) b57 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b74 : v 74 := u5x2 h.g18.c2255 b43 b73 b47 b76
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b223 : ¬ v 223 := u3x0 h.g30.c3908 (neg2 b75) b17
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  exact u2x2 h.g30.c3913 (neg2 b224) b96

theorem d11030 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 26 ∨ v 57 ∨ ¬ v 225 ∨ ¬ v 39 ∨ v 221 ∨ v 3 ∨ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b71 : ¬ v 71 := u3x1 h.g30.c3907 (neg2 b223) b3
  have b17 : v 17 := u3x2 h.g30.c3908 (neg2 b223) (neg2 b75)
  have b34 : v 34 := u5x0 h.g15.c1861 b69 b38 b71 b72
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b18 : ¬ v 18 := u4x1 h.g4.c393 (neg2 b17) (neg2 b33) (neg2 b34)
  exact u5x5 h.g12.c1379 b18 b69 b22 b23 b72

theorem d11031 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 39 ∨ v 1 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b59 : v 59 := u5x4 h.g36.c4666 b5 b35 b153 b189
  have b225 : v 225 := u5x4 h.g36.c4664 b5 b35 b153 b189
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u12x0 (d11030 v h) b26 b57 (neg2 b225) (neg2 b39) b221 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b38 : v 38 := u5x2 h.g16.c1945 b35 b73 (neg2 b83) b76
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  exact u3x3 h.g30.c3915 (neg2 b224) (neg2 b72) b3

theorem d11032 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 189 ∨ ¬ v 39 ∨ v 113 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b86 : ¬ v 86 := u5x2 h.g18.c2264 b43 b73 b47 b76
  have b46 : v 46 := u5x2 h.g18.c2273 b43 b73 b47 b76
  have b74 : v 74 := u5x2 h.g18.c2255 b43 b73 b47 b76
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  have b30 : ¬ v 30 := u4x1 h.g6.c537 (neg2 b25) (neg2 b41) (neg2 b46)
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b26 : v 26 := u5x0 h.g14.c1623 b69 b30 b31 b72
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b17 : ¬ v 17 := u4x0 h.g4.c365 (neg2 b18) (neg2 b25) (neg2 b26)
  exact u5x5 h.g33.c4208 b17 b127 b163 (neg2 b189) b57

theorem d11033 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 39 ∨ ¬ v 33 ∨ v 113 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b113 : ¬ v 113 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u11x0 (d11032 v h) (neg2 b189) (neg2 b39) b113 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : v 62 := u5x2 h.g21.c2923 b59 b73 b63 b76
  have b30 : ¬ v 30 := u4x1 h.g7.c593 (neg2 b25) (neg2 b57) (neg2 b62)
  exact u8x8 (d11017 v h) (neg2 b57) b30 b76 b73 (neg2 b39) (neg2 b25) (neg2 b62) (neg2 b33)

theorem d11034 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 1 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b189 : v 189 := u10x0 (d11031 v h) (neg2 b39) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  exact u10x10 (d11033 v h) (neg2 b189) (neg2 b39) (neg2 b33) b113 b5 b3 (neg2 b27) b76 b73 (neg2 b25)

theorem d11035 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 189 ∨ v 1 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b275 : ¬ v 275 := u3x0 h.g46.c6546 (neg2 b189) b1
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b39 : ¬ v 39 := u9x0 (d11034 v h) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b273 : ¬ v 273 := u2x0 (d8059 v h) b1
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b199 : ¬ v 199 := u5x3 h.g36.c4669 b5 b35 b153 b59
  have b51 : v 51 := u5x3 h.g36.c4672 b5 b35 b153 b59
  have b75 : v 75 := u5x3 h.g21.c2917 b59 b73 b62 b76
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b49 : ¬ v 49 := u4x2 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b51)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u5x0 (d9410 v h) (neg2 b262) (neg2 b266) (neg2 b18) (neg2 b158)
  have b6 : v 6 := u3x2 h.g45.c6440 (neg2 b262) (neg2 b163)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  have b276 : v 276 := u4x2 (d8060 v h) b273 b275 b274
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b84 : ¬ v 84 := u3x1 h.g26.c3520 (neg2 b162) b35
  have b244 : v 244 := u2x1 h.g46.c6553 (neg2 b276)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b66 : ¬ v 66 := u5x0 (d8638 v h) b1 b116 b35 b5
  have b53 : ¬ v 53 := u4x3 h.g3.c323 (neg2 b6) (neg2 b10) (neg2 b51)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d11036 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 57 ∨ ¬ v 189 ∨ v 5 ∨ v 153 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : ¬ v 59 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u5x3 h.g36.c4669 b5 b35 b153 b59
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b355 : ¬ v 355 := u3x0 h.g53.c7211 (neg2 b163) b59
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b327 : ¬ v 327 := u3x0 h.g50.c6979 (neg2 b163) b59
  exact u5x5 (d7784 v h) b57 b383 b355 (neg2 b189) b327

theorem d11037 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 1 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b39 : ¬ v 39 := u9x0 (d11034 v h) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b18 : v 18 := u3x2 h.g22.c3104 (neg2 b102) (neg2 b74)
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b57 : ¬ v 57 := u10x0 (d11035 v h) (neg2 b189) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b75 : v 75 := u5x3 h.g18.c2267 b43 b73 b46 b76
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c538 (neg2 b25) (neg2 b41) (neg2 b47)
  have b59 : v 59 := u6x0 (d11036 v h) b57 (neg2 b189) b5 b153 b35
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b48 : ¬ v 48 := u4x3 h.g6.c539 (neg2 b25) (neg2 b32) (neg2 b41)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b42 : v 42 := u5x0 h.g17.c2188 b69 b46 b71 b48
  exact u4x4 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d11038 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 26 ∨ v 57 ∨ ¬ v 225 ∨ v 30 ∨ v 221 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b221 : ¬ v 221 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b72 : v 72 := u5x4 h.g14.c1617 b26 b69 b30 b71
  have b223 : ¬ v 223 := u2x0 h.g30.c3905 b95
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d11039 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b39 : ¬ v 39 := u9x0 (d11034 v h) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1948 b35 b73 b39 b76
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b189 : ¬ v 189 := u9x0 (d11037 v h) b1 b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b59 : v 59 := u5x4 h.g36.c4666 b5 b35 b153 b189
  have b225 : v 225 := u5x4 h.g36.c4664 b5 b35 b153 b189
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b115 : ¬ v 115 := u7x0 (d11038 v h) b26 b57 (neg2 b225) b30 b221 b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  exact u5x5 h.g31.c3921 (neg2 b225) b221 b222 b223 b224

theorem d11040 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 26 ∨ v 57 ∨ ¬ v 225 ∨ v 3 ∨ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b221 : ¬ v 221 := u2x0 h.g30.c3889 b93
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b222 : ¬ v 222 := u3x0 h.g30.c3899 (neg2 b70) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b39 : ¬ v 39 := u12x4 (d11030 v h) (neg2 b116) b26 b57 (neg2 b225) b221 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u5x2 h.g16.c1949 b35 b73 b39 (neg2 b84)
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b71 : v 71 := u5x3 h.g14.c1617 b26 b69 b30 b72
  exact u3x3 h.g30.c3907 (neg2 b223) (neg2 b71) b3

theorem d11041 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b1 : v 1 := u8x0 (d11039 v h) b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : v 13 := u4x3 (d7895 v h) b76 b11 b5
  have b75 : v 75 := u5x3 h.g9.c885 b5 b73 b11 b76
  have b31 : ¬ v 31 := u4x3 h.g0.c62 (neg2 b1) (neg2 b13) (neg2 b25)
  have b39 : ¬ v 39 := u4x3 h.g1.c90 (neg2 b1) (neg2 b13) (neg2 b33)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b163 : ¬ v 163 := u10x3 (d11025 v h) b26 (neg2 b59) (neg2 b199) b3 (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b74 : v 74 := u5x2 h.g16.c1930 b35 b73 b39 b76
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  exact u4x4 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d11042 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b1 : v 1 := u8x0 (d11039 v h) b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b199 : v 199 := u2x0 (d10596 v h) (neg2 b1)
  have b59 : v 59 := u5x4 h.g36.c4669 b5 b35 b153 (neg2 b199)
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u8x0 (d11041 v h) b5 b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b75 : v 75 := u5x3 h.g16.c1942 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c90 (neg2 b1) (neg2 b33) (neg2 b39)
  have b74 : v 74 := u4x1 (d7877 v h) b76 b13 b5
  have b11 : v 11 := u5x2 h.g9.c891 b5 b73 b13 b76
  have b30 : ¬ v 30 := u4x3 h.g0.c61 (neg2 b1) (neg2 b11) (neg2 b25)
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b163 : ¬ v 163 := u10x3 (d11025 v h) b26 (neg2 b59) (neg2 b199) b3 (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b15 : ¬ v 15 := u4x1 h.g0.c63 (neg2 b1) (neg2 b25) (neg2 b32)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b189 : v 189 := u5x3 h.g44.c6129 b15 b40 b153 b64
  have b24 : v 24 := u4x0 (d10805 v h) (neg2 b74) (neg2 b75) b15
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  exact u4x4 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25) (neg2 b32)

theorem d11043 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 59 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b225 : ¬ v 225 := u10x3 (d11040 v h) (neg2 b116) b26 b57 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u5x2 h.g14.c1623 b26 b69 b31 b72
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b189 : v 189 := u5x3 h.g41.c5477 b11 b38 b153 b225
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11044 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 30 ∨ v 26 ∨ ¬ v 59 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b64 : ¬ v 64 := u4x3 h.g7.c606 (neg2 b27) (neg2 b32) (neg2 b59)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  exact u9x9 (d11024 v h) (neg2 b5) b188 b116 b64 b40 (neg2 b32) b3 (neg2 b27) (neg2 b25)

theorem d11045 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b26 : ¬ v 26 := u8x0 (d11029 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : v 38 := u8x0 (d11043 v h) (neg2 b59) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : v 31 := u9x0 (d11044 v h) b30 b26 (neg2 b59) (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g7.c605 (neg2 b27) (neg2 b31) (neg2 b59)
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b189 : v 189 := u5x3 h.g42.c5804 b13 b39 b153 b63
  have b41 : v 41 := u4x2 (d7989 v h) b3 b57 (neg2 b189)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11046 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11047 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 59 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g7.c594 (neg2 b25) (neg2 b31) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d11048 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 38 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b59 : ¬ v 59 := u7x0 (d11045 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b41 : ¬ v 41 := u8x0 (d11046 v h) (neg2 b31) (neg2 b38) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u8x0 (d11047 v h) (neg2 b31) (neg2 b38) b59 b76 b73 (neg2 b25) (neg2 b33)
  have b49 : v 49 := u4x3 (d7992 v h) b3 b57 b41
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g7.c649 (neg2 b33) (neg2 b38) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b49)
  exact u5x5 h.g19.c2598 b51 b73 b54 b55 b76

theorem d11049 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 31 ∨ v 30 ∨ ¬ v 5 ∨ v 3 ∨ ¬ v 27 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b221 : ¬ v 221 := u2x0 (d7959 v h) b1
  have b185 : ¬ v 185 := u2x0 (d7952 v h) b1
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b186 : ¬ v 186 := u3x0 h.g28.c3667 (neg2 b70) b3
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b32 : v 32 := u5x4 h.g14.c1625 b26 b69 b30 b31
  have b72 : v 72 := u5x4 h.g14.c1623 b26 b69 b30 b31
  have b40 : ¬ v 40 := u4x3 h.g6.c511 (neg2 b25) (neg2 b32) (neg2 b33)
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3683 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b64 : v 64 := u9x3 (d11024 v h) (neg2 b5) b188 b116 b40 (neg2 b32) b3 (neg2 b27) (neg2 b25)
  have b57 : ¬ v 57 := u4x2 h.g7.c595 (neg2 b25) (neg2 b32) (neg2 b64)
  have b189 : v 189 := u11x2 (d11019 v h) b26 (neg2 b5) b113 b3 b57 (neg2 b27) b30 b31 (neg2 b25) (neg2 b33)
  have b225 : ¬ v 225 := u7x3 (d11038 v h) (neg2 b115) b26 b57 b30 b221 b3
  have b187 : v 187 := u5x3 h.g28.c3689 (neg2 b189) b185 b186 b188
  have b56 : v 56 := u5x3 h.g44.c6133 b15 b40 b153 b225
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b49 : ¬ v 49 := u4x2 h.g6.c567 (neg2 b25) (neg2 b32) (neg2 b56)
  exact u3x3 h.g23.c3215 (neg2 b115) (neg2 b91) b49

theorem d11050 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 38 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : ¬ v 31 := u8x0 (d11048 v h) (neg2 b38) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u8x0 (d11049 v h) b31 b30 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g7.c621 (neg2 b33) (neg2 b38) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  have b86 : ¬ v 86 := u3x1 h.g22.c3107 (neg2 b102) b42
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d11051 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 274 ∨ v 2 ∨ v 34 ∨ v 1 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : v 225 := u5x4 h.g34.c4423 b2 b34 b153 (neg2 b194)
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d11052 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b30 : ¬ v 30 := u4x1 h.g6.c509 (neg2 b25) (neg2 b33) (neg2 b38)
  have b31 : ¬ v 31 := u8x0 (d11048 v h) (neg2 b38) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b26 : v 26 := u8x0 (d11049 v h) b31 b30 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b274 : ¬ v 274 := u3x0 h.g46.c6539 (neg2 b158) b2
  have b41 : ¬ v 41 := u8x0 (d11050 v h) (neg2 b38) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b230 : v 230 := u4x0 (d7984 v h) b3 b41 b194
  have b189 : v 189 := u5x3 h.g35.c4430 b2 b34 (neg2 b158) (neg2 b230)
  have b276 : ¬ v 276 := u3x0 h.g46.c6555 (neg2 b230) b2
  exact u4x4 (d7787 v h) b1 b276 (neg2 b189) b274

theorem d11053 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b38 : ¬ v 38 := u7x0 (d11052 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b6 : v 6 := u5x0 h.g10.c1123 b73 (neg2 b70) (neg2 b71) b76
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d11055 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b38 : ¬ v 38 := u7x0 (d11052 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b26 : ¬ v 26 := u7x0 (d11053 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u8x2 (d11049 v h) b26 b31 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g7.c622 (neg2 b33) (neg2 b39) (neg2 b41)
  exact u5x5 h.g18.c2273 b43 b73 b46 b47 b76

theorem d11056 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 4 ∨ v 41 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b158 : v 158 := u2x1 h.g45.c6438 (neg2 b262)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b230 : v 230 := u4x0 (d7987 v h) b3 b41 (neg2 b189)
  have b308 : v 308 := u4x3 (d9411 v h) b3 b306 b307
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d11057 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 11 ∨ ¬ v 30 ∨ v 26 ∨ ¬ v 116 ∨ v 38 ∨ v 3 ∨ v 35 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b262 : v 262 := u2x1 (d8055 v h) b261
  have b153 : ¬ v 153 := u3x1 h.g45.c6439 (neg2 b262) b3
  have b225 : v 225 := u5x4 h.g41.c5477 b11 b38 b153 b189
  have b62 : v 62 := u5x4 h.g41.c5479 b11 b38 b153 b189
  have b57 : v 57 := u10x2 (d11040 v h) (neg2 b116) b26 (neg2 b225) b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  exact u4x4 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57) (neg2 b62)

theorem d11058 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b102 : v 102 := u2x1 (d7933 v h) b101
  have b70 : v 70 := u2x1 h.g22.c3102 (neg2 b102)
  have b114 : ¬ v 114 := u3x0 h.g23.c3203 (neg2 b70) b3
  have b5 : v 5 := u7x0 (d11042 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b1 : ¬ v 1 := u4x0 h.g0.c58 (neg2 b5) (neg2 b25) (neg2 b27)
  have b113 : ¬ v 113 := u2x0 (d7937 v h) b1
  have b59 : ¬ v 59 := u7x0 (d11045 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b38 : ¬ v 38 := u7x0 (d11052 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b83 : ¬ v 83 := u5x3 h.g16.c1945 b35 b73 b38 b76
  have b39 : v 39 := u5x3 h.g16.c1948 b35 b73 b38 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b31 : ¬ v 31 := u4x1 h.g6.c510 (neg2 b25) (neg2 b33) (neg2 b39)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b26 : ¬ v 26 := u7x0 (d11053 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b30 : v 30 := u8x2 (d11049 v h) b26 b31 (neg2 b5) b3 (neg2 b27) (neg2 b25) (neg2 b33)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b41 : ¬ v 41 := u7x0 (d11055 v h) b3 (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b189 : v 189 := u12x0 (d11057 v h) b11 (neg2 b30) b26 (neg2 b116) b38 b3 b35 b76 b73 (neg2 b25) (neg2 b33)
  have b57 : v 57 := u4x1 (d7989 v h) b3 b41 (neg2 b189)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d11060 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 39 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b14 : ¬ v 14 := u4x1 h.g3.c258 (neg2 b3) (neg2 b33) (neg2 b39)
  have b70 : ¬ v 70 := u5x2 h.g10.c1126 b6 b73 b14 b76
  have b102 : ¬ v 102 := u2x0 h.g22.c3102 b70
  have b101 : v 101 := u2x0 (d7933 v h) b102
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : ¬ v 62 := u8x6 (d10991 v h) (neg2 b69) (neg2 b27) b76 (neg2 b57) (neg2 b39) (neg2 b25) (neg2 b33)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d11062 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 195 ∨ v 232 ∨ v 196 ∨ v 160 ∨ v 161 ∨ v 233 ∨ v 197 ∨ v 23 ∨ v 231 ∨ v 39 ∨ v 159 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inl z))
  have b232 : ¬ v 232 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u5x0 h.g31.c3987 b231 b232 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d11067 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 38 ∨ ¬ v 27 ∨ v 76 ∨ v 73 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : v 3 := u6x0 (d11058 v h) (neg2 b27) b76 b73 (neg2 b25) (neg2 b33)
  have b6 : ¬ v 6 := u4x1 h.g2.c226 (neg2 b3) (neg2 b25) (neg2 b27)
  have b12 : ¬ v 12 := u4x1 h.g3.c257 (neg2 b3) (neg2 b33) (neg2 b38)
  have b14 : v 14 := u5x3 h.g10.c1135 b6 b73 b12 b76
  have b59 : ¬ v 59 := u4x3 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g8.c677 (neg2 b33) (neg2 b38) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  exact u5x5 h.g21.c2923 b59 b73 b62 b63 b76

theorem d11071 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 3 ∨ ¬ v 27 ∨ v 76 ∨ ¬ v 25 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c58 (neg2 b1) (neg2 b25) (neg2 b27)
  have b11 : ¬ v 11 := u4x1 h.g1.c89 (neg2 b1) (neg2 b33) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g0.c6 (neg2 b1) (neg2 b3) (neg2 b14)
  exact u4x4 (d7895 v h) b76 b11 b5 b13

end Cached8101.EightSquare
